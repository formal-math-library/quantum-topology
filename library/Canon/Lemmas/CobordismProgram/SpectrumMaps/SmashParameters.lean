import Canon.CobordismProgram.SpectrumMaps
import Canon.Lemmas.CobordismProgram.SpectrumMaps.HomotopyCategory
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.HomotopyClass

/-!
# Spaces of maps out of the smash product with a simplicial set of parameters

The smash product `E ∧ L₊` of a spectrum of simplicial sets with a simplicial set `L` with a base
point added has the families of coherent maps out of it equal to the families out of `E` with `L`
added to the parameters.  So the components of its space of maps are the homotopy classes of maps
from `L` into the space of maps out of `E`; at singular complexes and stabilisations this is the
adjunction (6.7) that characterises spaces of maps of spectra.

## Main definitions

* `CobordismProgram.SpectrumSmash.obj E L`: the spectrum `E ∧ L₊`.
* `CobordismProgram.SpectrumSmash.familyEquiv`: families out of `E ∧ L₊`.
* `CobordismProgram.SpectrumSmash.classEquiv`: components of maps out of `E ∧ L₊`.
* `CobordismProgram.SpectrumSmash.mapsEquiv`: homotopy classes of maps into `spectrumMaps X Y`.

## Main statements

* `CobordismProgram.SpectrumSmash.mapsEquiv_restriction`: naturality in `L` and `X`.
* `CobordismProgram.SpectrumSmash.mapsEquiv_postcomp`: naturality in `Y`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismProgram.SpectrumSmash

open CoherentSpectrumMap

variable (E : SSet.Spectrum.{u}) (L : SSet.{u})

/-- The simplices of a level before the collapse: pairs and one more point. -/
abbrev Pre (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u :=
  (E.X n ⊗ L : SSet.{u}).obj k ⊕ PUnit.{u + 1}

/-- The pairs over the base point are collapsed to the added point. -/
def Rel (n : ℕ) (k : SimplexCategoryᵒᵖ) (a b : Pre E L n k) : Prop :=
  ∃ l, a = .inl (baseAt E n k, l) ∧ b = .inr PUnit.unit

/-- A simplicial operator on the simplices before the collapse. -/
def preMap (n : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) : Pre E L n k → Pre E L n l :=
  Sum.map ((E.X n ⊗ L : SSet.{u}).map θ) id

/-- Simplicial operators respect the collapse. -/
theorem rel_preMap (n : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (a b : Pre E L n k)
    (h : Rel E L n k a b) : Rel E L n l (preMap E L n θ a) (preMap E L n θ b) := by
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨L.map θ x, congrArg (fun y => Sum.inl (y, L.map θ x))
    (NatTrans.naturality_apply (E.base n) θ PUnit.unit).symm, rfl⟩

/-- The level of `E ∧ L₊`: the product with `L`, the fibre over the base point collapsed to an
added point. -/
def level (n : ℕ) : SSet.{u} where
  obj k := Quot (Rel E L n k)
  map θ := ↾Quot.map (preMap E L n θ) (rel_preMap E L n θ)
  map_id k := by
    ext ⟨p | p⟩
    · exact congrArg (fun q => Quot.mk _ (Sum.inl q))
        (ConcreteCategory.congr_hom ((E.X n ⊗ L).map_id k) p)
    · rfl
  map_comp θ θ' := by
    ext ⟨p | p⟩
    · exact congrArg (fun q => Quot.mk _ (Sum.inl q))
        (ConcreteCategory.congr_hom ((E.X n ⊗ L).map_comp θ θ') p)
    · rfl

/-- The suspension of a simplex of a level. -/
noncomputable def suspend (n : ℕ) (k : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{u}).obj k) :
    Quot (Rel E L n k) → Quot (Rel E L (n + 1) k) :=
  Quot.lift (fun a => Quot.mk _ (Sum.map
      (fun p : (E.X n ⊗ L : SSet.{u}).obj k => ((E.σ n).app k (p.1, e), p.2)) id a))
    fun _ _ h => by
      obtain ⟨x, rfl, rfl⟩ := h
      exact Quot.sound ⟨x, congrArg (fun y => Sum.inl (y, x)) (σ_base_apply E n k e), rfl⟩

/-- **The spectrum `E ∧ L₊`.** -/
noncomputable def obj : SSet.Spectrum.{u} :=
  SSet.Spectrum.mk (level E L)
  (fun n =>
    { app := fun k => ↾fun _ => (Quot.mk _ (Sum.inr PUnit.unit) : (level E L n).obj k)
      naturality := fun _ _ _ => rfl })
  (fun n =>
    { app := fun k => ↾fun p => (suspend E L n k p.2 p.1 : (level E L (n + 1)).obj k)
      naturality := fun k l θ => by
        ext ⟨⟨a⟩, e⟩
        rcases a with ⟨x, y⟩ | a
        · exact congrArg (fun z => Quot.mk _ (Sum.inl (z, L.map θ y)))
            (NatTrans.naturality_apply (E.σ n) θ ((x, e) : (E.X n ⊗ Δ[1] : SSet.{u}).obj k))
        · rfl })
  (fun n => by
    ext k ⟨_, e⟩
    rfl)
  (fun n => by
    ext k ⟨⟨a⟩, ⟨e, he⟩⟩
    rcases a with ⟨x, y⟩ | a
    · exact Quot.sound ⟨y, congrArg (fun z => Sum.inl (z, y)) (σ_boundary_apply E n k x he), rfl⟩
    · rfl)

/-- The product maps onto a level. -/
noncomputable def incl (n : ℕ) : E.X n ⊗ L ⟶ (obj E L).X n where
  app k := ↾fun p => (Quot.mk _ (Sum.inl p) : (level E L n).obj k)
  naturality _ _ _ := rfl

/-- The fibre over the base point goes to the base point. -/
theorem incl_base (n : ℕ) (k : SimplexCategoryᵒᵖ) (l : L.obj k) :
    (incl E L n).app k (baseAt E n k, l) = baseAt (obj E L) n k :=
  Quot.sound ⟨l, rfl, rfl⟩

variable {E L} {E' F F' : SSet.Spectrum.{u}} {L' M M' : SSet.{u}}

/-- The map of the simplices of a level of a map of spectra and a map of parameters. -/
noncomputable def levelMap (g : E ⟶ E') (ψ : L ⟶ L') (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Quot (Rel E L n k) → Quot (Rel E' L' n k) :=
  Quot.map (Sum.map (fun p : (E.X n ⊗ L : SSet.{u}).obj k => ((g.app n).app k p.1, ψ.app k p.2))
      id)
    fun _ _ h => by
      obtain ⟨x, rfl, rfl⟩ := h
      exact ⟨ψ.app k x, congrArg (fun y => Sum.inl (y, ψ.app k x)) (hom_base_apply g n k), rfl⟩

/-- **Functoriality of `E ∧ L₊` in both variables.** -/
noncomputable def map (g : E ⟶ E') (ψ : L ⟶ L') : obj E L ⟶ obj E' L' :=
  SSet.Spectrum.Hom.mk
  (fun n =>
    { app := fun k => ↾fun q => (levelMap g ψ n k q : (level E' L' n).obj k)
      naturality := fun k l θ => by
        ext ⟨a⟩
        rcases a with ⟨x, y⟩ | a
        · exact congrArg (fun z => Quot.mk _ (Sum.inl z))
            (Prod.ext (NatTrans.naturality_apply (g.app n) θ x) (NatTrans.naturality_apply ψ θ y))
        · rfl })
  (fun _ => rfl)
  (fun n => by
    ext k ⟨⟨a⟩, e⟩
    rcases a with ⟨x, y⟩ | a
    · exact congrArg (fun z => Quot.mk _ (Sum.inl (z, ψ.app k y))) (hom_σ_apply g n k x e)
    · rfl)

/-- The family out of `E` of a family out of `E ∧ L₊`. -/
noncomputable def unfamily (c : CoherentSpectrumMap (obj E L) F M) :
    CoherentSpectrumMap E F (M ⊗ L) :=
  ofApply (fun n => lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ incl E L n) (snd _ _ ≫ fst _ _) ≫
      c.app n)
    (fun n => (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ incl E L n) (snd _ _ ≫ fst _ _) ▷
      Δ[1] ▷ Δ[1]) ≫ c.homotopy n)
    (fun n k κ => (congrArg (fun x => (c.app n).app k (x, κ.1)) (incl_base E L n k κ.2)).trans
      (app_base_apply c n k κ.1))
    (fun n k x κ e => homotopy_zero_apply c n k ((incl E L n).app k (x, κ.2)) κ.1 e)
    (fun n k x κ e => homotopy_one_apply c n k ((incl E L n).app k (x, κ.2)) κ.1 e)
    (fun n k κ e h => (congrArg (fun x => (c.homotopy n).app k (((x, κ.1), e), h))
      (incl_base E L n k κ.2)).trans (homotopy_base_apply c n k κ.1 e h))
    fun n k x κ _ h he =>
      homotopy_boundary_apply c n k ((incl E L n).app k (x, κ.2)) κ.1 he h

/-- The value on a simplex of a level of a family out of `E`. -/
noncomputable def appAt (d : CoherentSpectrumMap E F (M ⊗ L)) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (m : M.obj k) : Quot (Rel E L n k) → (F.X n).obj k :=
  Quot.lift (Sum.elim (fun p => (d.app n).app k (p.1, (m, p.2))) fun _ => baseAt F n k)
    fun _ _ h => by
      obtain ⟨x, rfl, rfl⟩ := h
      exact app_base_apply d n k (m, x)

/-- The homotopy on a simplex of a level of a family out of `E`. -/
noncomputable def homotopyAt (d : CoherentSpectrumMap E F (M ⊗ L)) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (m : M.obj k) (e h : (Δ[1] : SSet.{u}).obj k) :
    Quot (Rel E L n k) → (F.X (n + 1)).obj k :=
  Quot.lift (Sum.elim (fun p => (d.homotopy n).app k (((p.1, (m, p.2)), e), h))
      fun _ => baseAt F (n + 1) k)
    fun _ _ h' => by
      obtain ⟨x, rfl, rfl⟩ := h'
      exact homotopy_base_apply d n k (m, x) e h

/-- The base points of a spectrum are natural. -/
theorem baseAt_map (F : SSet.Spectrum.{u}) (n : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    (F.X n).map θ (baseAt F n k) = baseAt F n l :=
  (NatTrans.naturality_apply (F.base n) θ PUnit.unit).symm

/-- The family out of `E ∧ L₊` of a family out of `E`. -/
noncomputable def family (d : CoherentSpectrumMap E F (M ⊗ L)) :
    CoherentSpectrumMap (obj E L) F M :=
  ofApply
    (fun n =>
      { app := fun k => ↾fun p => appAt d n k p.2 p.1
        naturality := fun k l θ => by
          ext ⟨⟨a⟩, m⟩
          rcases a with ⟨x, y⟩ | a
          · exact NatTrans.naturality_apply (d.app n) θ
              ((x, (m, y)) : (E.X n ⊗ (M ⊗ L) : SSet.{u}).obj k)
          · exact (baseAt_map F n θ).symm })
    (fun n =>
      { app := fun k => ↾fun p => homotopyAt d n k p.1.1.2 p.1.2 p.2 p.1.1.1
        naturality := fun k l θ => by
          ext ⟨⟨⟨⟨a⟩, m⟩, e⟩, h⟩
          rcases a with ⟨x, y⟩ | a
          · exact NatTrans.naturality_apply (d.homotopy n) θ
              ((((x, (m, y)), e), h) :
                (((E.X n ⊗ (M ⊗ L)) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k)
          · exact (baseAt_map F (n + 1) θ).symm })
    (fun _ _ _ => rfl)
    (fun n k x κ e => by
      obtain ⟨a⟩ := x
      rcases a with ⟨x, y⟩ | a
      · exact homotopy_zero_apply d n k x (κ, y) e
      · rfl)
    (fun n k x κ e => by
      obtain ⟨a⟩ := x
      rcases a with ⟨x, y⟩ | a
      · exact homotopy_one_apply d n k x (κ, y) e
      · exact (σ_base_apply F n k e).symm)
    (fun _ _ _ _ _ => rfl)
    fun n k x κ e h he => by
      obtain ⟨a⟩ := x
      rcases a with ⟨x, y⟩ | a
      · exact homotopy_boundary_apply d n k x (κ, y) he h
      · rfl

/-- **Families out of `E ∧ L₊` are families out of `E` with `L` added to the parameters.** -/
noncomputable def familyEquiv :
    CoherentSpectrumMap (obj E L) F M ≃ CoherentSpectrumMap E F (M ⊗ L) where
  toFun := unfamily
  invFun := family
  left_inv c := by
    refine ext_apply (fun n k x κ => ?_) fun n k x κ e h => ?_ <;> obtain ⟨a⟩ := x
    · rcases a with p | a
      · rfl
      · exact (app_base_apply c n k κ).symm
    · rcases a with p | a
      · rfl
      · exact (homotopy_base_apply c n k κ e h).symm
  right_inv d := ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- The bijection is natural in the parameters. -/
theorem familyEquiv_precomp (φ : M' ⟶ M) (c : CoherentSpectrumMap (obj E L) F M) :
    familyEquiv (c.precomp φ) = (familyEquiv c).precomp (φ ▷ L) :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- The inverse bijection is natural in the parameters. -/
theorem familyEquiv_symm_precomp (φ : M' ⟶ M) (d : CoherentSpectrumMap E F (M ⊗ L)) :
    (familyEquiv.symm d).precomp φ = familyEquiv.symm (d.precomp (φ ▷ L)) :=
  familyEquiv.injective (by
    rw [familyEquiv_precomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- `L` as the product with the point. -/
noncomputable def pointProd (L : SSet.{u}) : L ⟶ SSet.stdSimplex.obj ⦋0⦌ ⊗ L :=
  lift (SSet.stdSimplex.isTerminalObj₀.from L) (𝟙 L)

/-- The projection from the product with the point is inverse to `pointProd`. -/
theorem snd_pointProd (L : SSet.{u}) :
    snd (SSet.stdSimplex.obj ⦋0⦌) L ≫ pointProd L = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) rfl

/-- The symmetry of the product with the interval. -/
noncomputable def swap (L : SSet.{u}) : L ⊗ Δ[1] ⟶ (SSet.stdSimplex.obj ⦋1⦌ : SSet.{u}) ⊗ L :=
  lift (snd _ _) (fst _ _)

/-- The inverse symmetry. -/
noncomputable def swapBack (L : SSet.{u}) :
    (SSet.stdSimplex.obj ⦋1⦌ : SSet.{u}) ⊗ L ⟶ L ⊗ Δ[1] :=
  lift (snd _ _) (fst _ _)

/-- The face `1` of the product with the interval is the end `0`. -/
theorem pointProd_δ_one (L : SSet.{u}) :
    pointProd L ≫ (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ▷ L) =
      SSet.ι₀ ≫ swap L := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
  ext k l
  exact SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => rfl)))

/-- The face `0` of the product with the interval is the end `1`. -/
theorem pointProd_δ_zero (L : SSet.{u}) :
    pointProd L ≫ (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ▷ L) =
      SSet.ι₁ ≫ swap L := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
  ext k l
  exact SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => rfl)))

/-- The map into the space of maps out of `E` of a vertex of the one out of `E ∧ L₊`. -/
noncomputable def ofVertex (c : (coherentMapsSpace (obj E L) F) _⦋0⦌) :
    L ⟶ coherentMapsSpace E F :=
  homEquiv.symm ((familyEquiv c).precomp (pointProd L))

/-- The vertex of a map into the space of maps out of `E`. -/
noncomputable def toVertex (φ : L ⟶ coherentMapsSpace E F) :
    (coherentMapsSpace (obj E L) F) _⦋0⦌ :=
  familyEquiv.symm ((homEquiv φ).precomp (snd _ L))

/-- Restricting a family along the identity of its parameters. -/
theorem precomp_id (f : CoherentSpectrumMap E F M) : f.precomp (𝟙 M) = f :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- The vertex of the map of a vertex. -/
theorem toVertex_ofVertex (c : (coherentMapsSpace (obj E L) F) _⦋0⦌) :
    toVertex (ofVertex c) = c := by
  refine (congrArg (fun d => familyEquiv.symm (d.precomp (snd _ L)))
    (homEquiv.apply_symm_apply _)).trans (Eq.trans ?_ (familyEquiv.symm_apply_apply c))
  exact congrArg familyEquiv.symm ((precomp_precomp _ _ _).trans
    ((congrArg (fun w => (familyEquiv c).precomp w) (snd_pointProd L)).trans (precomp_id _)))

/-- The map of the vertex of a map. -/
theorem ofVertex_toVertex (φ : L ⟶ coherentMapsSpace E F) : ofVertex (toVertex φ) = φ := by
  refine Eq.trans (congrArg homEquiv.symm ?_) (homEquiv.symm_apply_apply φ)
  exact ((congrArg (fun d => CoherentSpectrumMap.precomp (pointProd L) d)
    (familyEquiv.apply_symm_apply _)).trans (precomp_precomp _ _ _)).trans (precomp_id _)

/-- An edge of the space of maps out of `E ∧ L₊` gives homotopic maps. -/
theorem mk_ofVertex_eq_of_edge ⦃x₀ x₁ : (coherentMapsSpace (obj E L) F) _⦋0⦌⦄
    (e : (coherentMapsSpace (obj E L) F).Edge x₀ x₁) :
    HomotopyClass.mk (ofVertex x₀) = HomotopyClass.mk (ofVertex x₁) := by
  let c : CoherentSpectrumMap (obj E L) F (SSet.stdSimplex.obj ⦋1⦌) := e.edge
  refine HomotopyClass.mk_eq_of_homotopy
    (homotopyOfEnds (homEquiv.symm ((familyEquiv c).precomp (swap L))) ?_ ?_)
  · refine homEquiv.injective ?_
    rw [homEquiv_comp, Equiv.apply_symm_apply, precomp_precomp, ← pointProd_δ_one,
      ← precomp_precomp, ← familyEquiv_precomp]
    exact (congrArg (fun z => (familyEquiv z).precomp (pointProd L)) e.src_eq).trans
      (homEquiv.apply_symm_apply _).symm
  · refine homEquiv.injective ?_
    rw [homEquiv_comp, Equiv.apply_symm_apply, precomp_precomp, ← pointProd_δ_zero,
      ← precomp_precomp, ← familyEquiv_precomp]
    exact (congrArg (fun z => (familyEquiv z).precomp (pointProd L)) e.tgt_eq).trans
      (homEquiv.apply_symm_apply _).symm

/-- A homotopy gives an edge of the space of maps out of `E ∧ L₊`. -/
theorem mk_toVertex_eq_of_homotopy {f g : L ⟶ coherentMapsSpace E F} (H : SSet.Homotopy f g) :
    SSet.π₀.mk (toVertex f) = SSet.π₀.mk (toVertex g) := by
  let c : (coherentMapsSpace (obj E L) F) _⦋1⦌ :=
    familyEquiv.symm ((homEquiv H.h).precomp (swapBack L))
  have key : ∀ (i : Fin 2) (ι : L ⟶ L ⊗ Δ[1]),
      pointProd L ≫ (SSet.stdSimplex.map (SimplexCategory.δ i) ▷ L) = ι ≫ swap L →
        (familyEquiv.symm ((homEquiv H.h).precomp (swapBack L))).precomp
            (SSet.stdSimplex.map (SimplexCategory.δ i)) = toVertex (ι ≫ H.h) := by
    intro i ι hι
    rw [familyEquiv_symm_precomp, toVertex, homEquiv_comp, precomp_precomp, precomp_precomp]
    refine congrArg (fun w => familyEquiv.symm ((homEquiv H.h).precomp w)) ?_
    calc SSet.stdSimplex.map (SimplexCategory.δ i) ▷ L ≫ swapBack L
        = (snd (SSet.stdSimplex.obj ⦋0⦌) L ≫ pointProd L) ≫
            SSet.stdSimplex.map (SimplexCategory.δ i) ▷ L ≫ swapBack L := by
          rw [snd_pointProd]; exact (Category.id_comp _).symm
      _ = snd (SSet.stdSimplex.obj ⦋0⦌) L ≫
            (pointProd L ≫ SSet.stdSimplex.map (SimplexCategory.δ i) ▷ L) ≫ swapBack L := by
          simp only [Category.assoc]
      _ = snd (SSet.stdSimplex.obj ⦋0⦌) L ≫ ι := by
          rw [hι, Category.assoc]; rfl
  exact SSet.π₀.sound
    { edge := c
      src_eq := (key 1 _ (pointProd_δ_one L)).trans (congrArg toVertex H.h₀)
      tgt_eq := (key 0 _ (pointProd_δ_zero L)).trans (congrArg toVertex H.h₁) }

/-- **Components of maps out of `E ∧ L₊` are homotopy classes of maps from `L` to the space of
maps out of `E`.** -/
noncomputable def classEquiv :
    SSet.π₀ (coherentMapsSpace (obj E L) F) ≃ HomotopyClass L (coherentMapsSpace E F) where
  toFun := SSet.π₀.lift (fun c => HomotopyClass.mk (ofVertex c)) mk_ofVertex_eq_of_edge
  invFun := Quot.lift (fun φ => SSet.π₀.mk (toVertex φ))
    fun _ _ ⟨H⟩ => mk_toVertex_eq_of_homotopy H
  left_inv c := by
    induction c with | mk v => exact congrArg SSet.π₀.mk (toVertex_ofVertex v)
  right_inv φ := by
    induction φ using Quot.ind with | mk f => exact congrArg HomotopyClass.mk (ofVertex_toVertex f)

/-- Composition with a map of the targets, on the map of a family. -/
theorem homEquiv_symm_postcomp (h : F ⟶ F') (d : CoherentSpectrumMap E F L) :
    homEquiv.symm (d.postcomp h) = homEquiv.symm d ≫ coherentMapsSpace.map E h := by
  ext k κ
  exact ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- The bijection on components is natural in the spectrum and in `L`. -/
theorem classEquiv_restriction (g : E ⟶ E') (ψ : L ⟶ L')
    (c : SSet.π₀ (coherentMapsSpace (obj E' L') F)) :
    classEquiv (SSet.mapπ₀ (coherentMapsSpace.restriction (map g ψ) F) c) =
      HomotopyClass.postcomp L (coherentMapsSpace.restriction g F)
        (HomotopyClass.precomp ψ _ (classEquiv c)) := by
  induction c with | mk v => ?_
  refine congrArg HomotopyClass.mk (homEquiv.injective ?_)
  rw [coherentMapsSpace.homEquiv_restriction, homEquiv_comp, ofVertex, ofVertex,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- The bijection on components is natural in the target. -/
theorem classEquiv_map (h : F ⟶ F') (c : SSet.π₀ (coherentMapsSpace (obj E L) F)) :
    classEquiv (SSet.mapπ₀ (coherentMapsSpace.map (obj E L) h) c) =
      HomotopyClass.postcomp L (coherentMapsSpace.map E h) (classEquiv c) := by
  induction c with | mk v => ?_
  refine congrArg HomotopyClass.mk (Eq.trans ?_ (homEquiv_symm_postcomp h _))
  exact congrArg homEquiv.symm (ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl)

variable {X X' Y Y' : SequentialSpectrum.{0}} {P P' : SSet.{0}}

open coherentMapsSpace in
/-- **The adjunction (6.7)**: homotopy classes of maps from `P` to the space of maps from `X` to
`Y` are the maps from `X ∧ P₊` to `Y` in `ho S`, with the singular complex for `X`. -/
noncomputable def mapsEquiv :
    HomotopyClass P (spectrumMaps X Y) ≃
      SequentialSpectrum.HomotopyClasses
        (spectrumRealisation.obj (obj (singularSpectrum.obj X) P)) Y :=
  classEquiv.symm.trans (Equiv.ofBijective homotopyMap (bijective_homotopyMap _ Y))

open coherentMapsSpace in
/-- The adjunction is natural in `P` and in `X`. -/
theorem mapsEquiv_restriction (f : X ⟶ X') (ψ : P ⟶ P')
    (c : HomotopyClass P' (spectrumMaps X' Y)) :
    mapsEquiv (HomotopyClass.postcomp P ((spectrumMapsFunctor.map f.op).app Y)
        (HomotopyClass.precomp ψ _ c)) =
      realisationHo.map (map (singularSpectrum.map f) ψ) ≫ mapsEquiv c := by
  obtain ⟨d, rfl⟩ := classEquiv.surjective c
  refine Eq.trans ?_ ((homotopyMap_restriction (map (singularSpectrum.map f) ψ) d).trans
    (congrArg (_ ≫ ·) (congrArg homotopyMap (classEquiv.symm_apply_apply d)).symm))
  exact congrArg homotopyMap (classEquiv.injective
    ((classEquiv.apply_symm_apply _).trans
      (classEquiv_restriction (singularSpectrum.map f) ψ d).symm))

open coherentMapsSpace in
/-- The adjunction is natural in `Y`. -/
theorem mapsEquiv_postcomp (g : Y ⟶ Y') (c : HomotopyClass P (spectrumMaps X Y)) :
    mapsEquiv (HomotopyClass.postcomp P ((spectrumMapsFunctor.obj (op X)).map g) c) =
      mapsEquiv c ≫ SequentialSpectrum.toHomotopyCategory.map g := by
  obtain ⟨d, rfl⟩ := classEquiv.surjective c
  refine Eq.trans ?_ ((homotopyMap_map g d).trans
    (congrArg (· ≫ _) (congrArg homotopyMap (classEquiv.symm_apply_apply d)).symm))
  exact congrArg homotopyMap (classEquiv.injective
    ((classEquiv.apply_symm_apply _).trans
      (classEquiv_map (simplicialStabilisation.map g) d).symm))

end CobordismProgram.SpectrumSmash
