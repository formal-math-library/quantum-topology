import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Homotopy
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Weak equivalences of cofibrant simplicial algebras are invertible

The fibre product of a map `f : X ⟶ Y` with the paths in `Y` retracts onto `X` by a trivial
fibration and maps to `Y` by a fibration, which is trivial when `f` is a weak equivalence.  So
such a map between cofibrant algebras has an inverse up to simplicial homotopy and is invertible
in the coherent nerve.

## Main results

* `DerivedGeometry.SimplicialAlgebra.exists_homotopyInverse`.
* `DerivedGeometry.SimplicialAlgebra.isInvertibleEdge_of_weakEquivalence`.

Original citation: Quillen, Homotopical algebra.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886, Proposition 3.3.10.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory CoherentNerve Limits HomotopicalAlgebra SSet SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry.SimplicialAlgebra

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)} {K Z X : SSet.{u}}

attribute [local instance] preservesLimits_underlying

/-- The value of a family at a vertex. -/
def powerEval (a : K _⦋0⦌) (B : SimplicialObject (CommAlgCat.{u} k)) : power K B ⟶ B where
  app n := CommAlgCat.ofHom ((Pi.evalAlgHom k (fun i : PowerIndex K n => B.obj i.1)
    ⟨n, K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op a, 𝟙 n⟩).comp (powerSubalgebra K B n).val)
  naturality n n' ρ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    refine Eq.trans ?_ (x.2 ρ _ _).symm
    refine Eq.trans (powerSubalgebra_apply_congr x _ ((Category.comp_id ρ).trans
      (Category.id_comp ρ).symm)) ?_
    have key : ∀ {b b' : K.obj n'} (θ : n ⟶ n'), b = b' → x.1 ⟨n', b, θ⟩ = x.1 ⟨n', b', θ⟩ := by
      rintro b _ θ rfl
      rfl
    exact key _ ((Functor.map_comp_apply K (SimplexCategory.const n.unop ⦋0⦌ 0).op ρ a).symm.trans rfl).symm

/-- The constant families. -/
def powerConst (K : SSet.{u}) (B : SimplicialObject (CommAlgCat.{u} k)) : B ⟶ power K B where
  app n := CommAlgCat.ofHom ((AlgHom.pi fun i : PowerIndex K n => (B.map i.2.2).hom).codRestrict _
    fun x l l' ρ a θ => by
      change (B.map ρ).hom ((B.map θ).hom x) = (B.map (θ ≫ ρ)).hom x
      rw [B.map_comp]
      rfl)
  naturality n n' ρ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => Subtype.ext (funext fun i => ?_))
    change (B.map i.2.2).hom ((B.map ρ).hom x) = (B.map (ρ ≫ i.2.2)).hom x
    rw [B.map_comp]
    rfl

theorem powerConst_eval (a : K _⦋0⦌) : powerConst K B ≫ powerEval a B = 𝟙 B := by
  refine NatTrans.ext (funext fun n => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
  change (B.map (𝟙 n)).hom x = x
  rw [B.map_id]
  rfl

/-- The vertex of a mapping object at a map into a power and a vertex. -/
theorem powerHomEquiv_app_vertex (g : A ⟶ power K B) (a : K _⦋0⦌) :
    (powerHomEquiv g).app _ a = homEquiv' A B (g ≫ powerEval a B) :=
  Functor.functorHom_ext fun l θ => CommAlgCat.hom_ext (AlgHom.ext fun x => by
    change ((g.app l).hom x).1 ⟨l, K.map θ a, 𝟙 l⟩ =
      ((g.app l).hom x).1 ⟨l, K.map (SimplexCategory.const l.unop ⦋0⦌ 0).op a, 𝟙 l⟩
    rw [show θ = (SimplexCategory.const l.unop ⦋0⦌ 0).op from
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)])

theorem underlyingPowerEquiv_comp_powerEval (f : Z ⟶ (underlying k).obj (power K B))
    (a : K _⦋0⦌) :
    f ≫ (underlying k).map (powerEval a B) = lift (SSet.const a) (𝟙 Z) ≫ underlyingPowerEquiv f :=
  rfl

/-- A simplex of the boundary of the interval is constant. -/
theorem boundary_one_const {l : SimplexCategoryᵒᵖ}
    (s : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).obj l) (i : Fin (l.unop.len + 1)) :
    (stdSimplex.objEquiv s.1).toOrderHom i = (stdSimplex.objEquiv s.1).toOrderHom 0 := by
  by_contra h
  refine s.2 fun j => ?_
  have h2 : ∀ a b c : Fin 2, a ≠ b → a = c ∨ b = c := by decide
  rcases h2 _ _ j h with e | e
  · exact ⟨i, e⟩
  · exact ⟨0, e⟩

/-- Two maps, as a map out of the product with the boundary of the interval. -/
def endsDesc (g₀ g₁ : Z ⟶ X) :
    ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Z ⟶ X where
  app l := ↾fun x => if (stdSimplex.objEquiv x.1.1).toOrderHom 0 = (0 : Fin 2) then g₀.app l x.2
    else g₁.app l x.2
  naturality l l' ρ := by
    ext x
    have e : (stdSimplex.objEquiv ((((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).map
        ρ x.1)).1).toOrderHom 0 = (stdSimplex.objEquiv x.1.1).toOrderHom 0 :=
      boundary_one_const x.1 _
    change (if (stdSimplex.objEquiv ((((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).map
        ρ x.1)).1).toOrderHom 0 = (0 : Fin 2) then g₀.app l' (Z.map ρ x.2)
      else g₁.app l' (Z.map ρ x.2)) = X.map ρ _
    rw [e, NatTrans.naturality_apply g₀ ρ x.2, NatTrans.naturality_apply g₁ ρ x.2]
    split_ifs with h
    · exact congrArg (X.map ρ) (if_pos h).symm
    · exact congrArg (X.map ρ) (if_neg h).symm

/-- A constant simplex of the interval is the degeneracy of its first vertex. -/
theorem eq_map_const_of_boundary_one {l : SimplexCategoryᵒᵖ}
    (s : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).obj l) :
    s.1 = (Δ[1] : SSet.{u}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm ((stdSimplex.objEquiv s.1).toOrderHom 0)) :=
  stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => boundary_one_const s i)))

/-- A map out of the product with the interval restricts on the boundary to its two ends. -/
theorem whiskerRight_boundary_one (f : Δ[1] ⊗ Z ⟶ X) :
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Z ≫ f =
      endsDesc (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ f)
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ f) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => ?_
  change f.app l (x.1.1, x.2) = ite _ _ _
  have e := eq_map_const_of_boundary_one x.1
  split_ifs with h
  · rw [h] at e
    exact congrArg (fun t => f.app l (t, x.2)) e
  · rw [Fin.eq_one_of_ne_zero _ h] at e
    exact congrArg (fun t => f.app l (t, x.2)) e

/-- Restricting two maps out of the product with the boundary. -/
theorem whiskerLeft_endsDesc {Z' : SSet.{u}} (t : Z' ⟶ Z) (g₀ g₁ : Z ⟶ X) :
    ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ◁ t ≫ endsDesc g₀ g₁ =
      endsDesc (t ≫ g₀) (t ≫ g₁) :=
  rfl

/-- Two maps composed with a map. -/
theorem endsDesc_comp {Y : SSet.{u}} (g₀ g₁ : Z ⟶ X) (h : X ⟶ Y) :
    endsDesc g₀ g₁ ≫ h = endsDesc (g₀ ≫ h) (g₁ ≫ h) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact apply_ite (h.app l) _ _ _

/-- A map twice over is the projection followed by it. -/
theorem endsDesc_self (g : Z ⟶ X) : endsDesc g g = snd _ Z ≫ g :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => ite_self _

/-- **Paths lift** with both ends prescribed, over anodyne inclusions. -/
theorem exists_pathLift (T : Z.Subcomplex)
    (hT : anodyneExtensions (T.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι)
    [KanComplex X] (a : Δ[1] ⊗ (T : SSet.{u}) ⟶ X) (g₀ g₁ : Z ⟶ X)
    (h₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ a = T.ι ≫ g₀)
    (h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ a = T.ι ≫ g₁) :
    ∃ g : Δ[1] ⊗ Z ⟶ X, Δ[1] ◁ T.ι ≫ g = a ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ g = g₀ ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ g = g₁ := by
  have hiso : anodyneExtensions ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd T).ι :=
    (anodyneExtensions.arrow_mk_iso_iff (Arrow.isoMk (Subcomplex.unionProd.symmIso T _) (β_ Z Δ[1])
      (by rfl))).1 hT
  have sq' : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (T : SSet.{u}) ≫ a =
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ◁ T.ι ≫ endsDesc g₀ g₁ := by
    rw [whiskerRight_boundary_one, whiskerLeft_endsDesc, h₀, h₁]
  let u := (Subcomplex.unionProd.isPushout _ T).desc a (endsDesc g₀ g₁) sq'
  have := hiso (terminal.from X) (mem_fibrations _)
  have sq : CommSq u ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd T).ι (terminal.from X)
      (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have hu : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Z ≫ sq.lift = endsDesc g₀ g₁ := by
    rw [← Subcomplex.unionProd.ι₂_ι_assoc, sq.fac_left, IsPushout.inr_desc]
  refine ⟨sq.lift, by rw [← Subcomplex.unionProd.ι₁_ι_assoc, sq.fac_left, IsPushout.inl_desc],
    ?_, ?_⟩
  · have h := congrArg (fun φ => lift (SSet.const (⟨stdSimplex.obj₀Equiv.symm 0,
      by rw [boundary_obj_eq_univ 0 1]; trivial⟩ :
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌)) (𝟙 Z) ≫ φ) hu
    exact h.trans (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => rfl)
  · have h := congrArg (fun φ => lift (SSet.const (⟨stdSimplex.obj₀Equiv.symm 1,
      by rw [boundary_obj_eq_univ 0 1]; trivial⟩ :
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌)) (𝟙 Z) ≫ φ) hu
    exact h.trans (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => rfl)

/-- Evaluation at the first end of paths is a trivial fibration. -/
theorem trivialFibrations_powerEval (B : SimplicialObject (CommAlgCat.{u} k)) :
    SSet.trivialFibrations ((underlying k).map
      (powerEval (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) B : power Δ[1] B ⟶ B)) := by
  let P := (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)
  let v₀ : (P : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2), fun h => by
    have h1 : (1 : Fin 2) ∈ (Set.univ : Set (Fin 2)) := trivial
    rw [← h] at h1
    rcases h1 with ⟨j, hj⟩ | hj
    · exact absurd hj (show (0 : Fin 2) ≠ 1 by decide)
    · exact absurd hj (show (1 : Fin 2) ≠ 0 by decide)⟩
  let ρ : power (P : SSet.{u}) B ⟶ B := powerEval v₀ B
  have hP : ∀ (l : SimplexCategoryᵒᵖ) (s : (P : SSet.{u}).obj l),
      s = (P : SSet.{u}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op v₀ := fun l s => by
    refine Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun j => ?_))))
    by_contra hne
    refine s.2 (Set.eq_univ_of_forall fun c => ?_)
    rcases (show ∀ c : Fin 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl ⟨j, (show ∀ c : Fin 2, c ≠ 0 → c = 1 by decide) _ hne⟩
  have : IsIso ((underlying k).map ρ) := by
    have : ∀ n, IsIso (((underlying k).map ρ).app n) := fun n => by
      refine (CategoryTheory.isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun b => ?_⟩
      · refine Subtype.ext (funext fun i => ?_)
        obtain ⟨l, s, θ⟩ := i
        obtain rfl := hP l s
        have key : ∀ z : powerSubalgebra (P : SSet.{u}) B n,
            z.1 ⟨l, (P : SSet.{u}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op v₀, θ⟩ =
              (B.map θ).hom (z.1 ⟨n, (P : SSet.{u}).map
                (SimplexCategory.const n.unop ⦋0⦌ 0).op v₀, 𝟙 n⟩) := fun z => by
          rw [z.2 θ _ (𝟙 n), ← Functor.map_comp_apply]
          exact powerSubalgebra_apply_congr z _ (Category.id_comp θ).symm
        exact (key x).trans ((congrArg (B.map θ).hom h).trans (key y).symm)
      · exact ⟨((underlying k).map (powerConst (P : SSet.{u}) B)).app n b,
          DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
            (NatTrans.congr_app (powerConst_eval (B := B) _) n)) b⟩
    exact NatIso.isIso_of_isIso_app _
  have e : powerEval (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) B = powerPre P.ι B ≫ ρ :=
    NatTrans.ext (funext fun n => rfl)
  rw [e, Functor.map_comp]
  exact SSet.trivialFibrations_comp
    (trivialFibrations_powerPre P B fun m => prodStdSimplex.anodyneExtensions_unionProd_ι 0 m)
    (SSet.trivialFibrations_of_isIso _)

/-- **A weak equivalence of cofibrant algebras has an inverse up to simplicial homotopy.** -/
theorem exists_homotopyInverse (hA : isCofibrant k A) (hB : isCofibrant k B) (f : A ⟶ B)
    (hf : HigherCat.IsWeakEquivalence ((underlying k).map f)) :
    ∃ (g : B ⟶ A) (s : (sHom A A) _⦋1⦌) (t : (sHom B B) _⦋1⦌),
      (sHom A A).δ 1 s = homEquiv' A A (f ≫ g) ∧ (sHom A A).δ 0 s = homEquiv' A A (𝟙 A) ∧
      (sHom B B).δ 1 t = homEquiv' B B (g ≫ f) ∧ (sHom B B).δ 0 t = homEquiv' B B (𝟙 B) := by
  let e₀ : power Δ[1] B ⟶ B := powerEval (stdSimplex.obj₀Equiv.symm 0) B
  let e₁ : power Δ[1] B ⟶ B := powerEval (stdSimplex.obj₀Equiv.symm 1) B
  let q : pullback f e₀ ⟶ A := pullback.fst _ _
  let p : pullback f e₀ ⟶ B := pullback.snd _ _ ≫ e₁
  let i : A ⟶ pullback f e₀ := pullback.lift (𝟙 A) (f ≫ powerConst Δ[1] B) (by
    rw [Category.id_comp, Category.assoc, powerConst_eval, Category.comp_id])
  have hiq : i ≫ q = 𝟙 A := pullback.lift_fst _ _ _
  have hip : i ≫ p = f := by
    rw [pullback.lift_snd_assoc, Category.assoc, powerConst_eval, Category.comp_id]
  have hsq := (IsPullback.of_hasPullback f e₀).map (underlying k)
  have hq : SSet.trivialFibrations ((underlying k).map q) :=
    SSet.trivialFibrations_of_isPullback hsq.flip (trivialFibrations_powerEval B)
  have : KanComplex ((underlying k).obj A) := kanComplex_underlying A
  have : KanComplex ((underlying k).obj B) := kanComplex_underlying B
  have : Fibration ((underlying k).map p) := by
    rw [fibration_iff]
    intro _ _ _ h
    simp only [J, MorphismProperty.iSup_iff] at h
    obtain ⟨m, ⟨j⟩⟩ := h
    refine ⟨fun {a b} sq => ?_⟩
    obtain ⟨a', ha'⟩ : ∃ a' : Δ[m + 1] ⟶ (underlying k).obj A,
        Λ[m + 1, j].ι ≫ a' = a ≫ (underlying k).map q := by
      have sq' : CommSq (a ≫ (underlying k).map q) Λ[m + 1, j].ι (terminal.from _)
          (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
      exact ⟨sq'.lift, sq'.fac_left⟩
    let l₀ := underlyingPowerEquiv (a ≫ (underlying k).map (pullback.snd f e₀))
    obtain ⟨g, hg, hg₀, hg₁⟩ := exists_pathLift (Λ[m + 1, j] : (Δ[m + 1] : SSet.{u}).Subcomplex)
      (prodStdSimplex.anodyneExtensions_unionProd_ι j 1) l₀ (a' ≫ (underlying k).map f) b
      (by
        rw [← underlyingPowerEquiv_comp_powerEval, Category.assoc, ← Functor.map_comp,
          ← pullback.condition, Functor.map_comp, reassoc_of% ha'])
      (by
        rw [← underlyingPowerEquiv_comp_powerEval, Category.assoc, ← Functor.map_comp]
        exact sq.w)
    refine CommSq.HasLift.mk' ⟨hsq.lift a' (underlyingPowerEquiv.symm g) ?_, ?_, ?_⟩
    · rw [underlyingPowerEquiv_comp_powerEval, Equiv.apply_symm_apply, hg₀]
    · refine hsq.hom_ext ?_ ?_
      · rw [Category.assoc, hsq.lift_fst, ha']
      · rw [Category.assoc, hsq.lift_snd]
        refine underlyingPowerEquiv.injective ?_
        rw [underlyingPowerEquiv_comp, Equiv.apply_symm_apply, hg]
    · rw [Functor.map_comp, hsq.lift_snd_assoc, underlyingPowerEquiv_comp_powerEval,
        Equiv.apply_symm_apply, hg₁]
  have hp : SSet.trivialFibrations ((underlying k).map p) := by
    refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence ?_
    have hi : HigherCat.IsWeakEquivalence ((underlying k).map i) := by
      refine (HigherCat.isWeakEquivalence_of_rlp_monomorphisms hq).of_comp_right ?_
      rw [← Functor.map_comp, hiq, CategoryTheory.Functor.map_id]
      exact HigherCat.isWeakEquivalence_of_isIso (𝟙 _)
    refine hi.of_comp_left ?_
    rw [← Functor.map_comp, hip]
    exact hf
  obtain ⟨σ, hσ⟩ := hB p hp (𝟙 B)
  have hσf : (σ ≫ q) ≫ f = (σ ≫ pullback.snd f e₀) ≫ e₀ := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  let t : (sHom B B) _⦋1⦌ := SSet.yonedaEquiv (powerHomEquiv (σ ≫ pullback.snd f e₀))
  have hend : ∀ (φ : Δ[1] ⟶ sHom B B) (i : Fin 2),
      (sHom B B).δ i (SSet.yonedaEquiv φ) =
        φ.app _ ((Δ[1] : SSet.{u}).δ i (stdSimplex.objEquiv.symm (𝟙 _))) :=
    fun φ i => (NatTrans.naturality_apply φ (SimplexCategory.δ i).op _).symm
  let u : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ sHom A (pullback f e₀) :=
    (ρ_ _).inv ≫ endsDesc (Z := 𝟙_ SSet.{u})
      (SSet.const (homEquiv' A _ (f ≫ σ))) (SSet.const (homEquiv' A _ i))
  obtain ⟨l, hl, -⟩ := exists_sHom_lift hA (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
    (fun n => hp _ (MorphismProperty.monomorphisms.infer_property _))
    (u := u) (v := SSet.const (homEquiv' A B f)) (by
      rw [Category.assoc, endsDesc_comp, SSet.const_comp, SSet.const_comp]
      have h₀ : (eHomWhiskerLeft SSet A p).app _ (homEquiv' A _ (f ≫ σ)) = homEquiv' A B f :=
        (show _ = homEquiv' A B ((f ≫ σ) ≫ p) from Functor.functorHom_ext fun _ _ => rfl).trans
          (congrArg (homEquiv' A B) (by rw [Category.assoc, hσ, Category.comp_id]))
      have h₁ : (eHomWhiskerLeft SSet A p).app _ (homEquiv' A _ i) = homEquiv' A B f :=
        (show _ = homEquiv' A B (i ≫ p) from Functor.functorHom_ext fun _ _ => rfl).trans
          (congrArg (homEquiv' A B) hip)
      rw [h₀, h₁, endsDesc_self]
      rfl)
  have hvertex : ∀ (j : Fin 2), (Δ[1] : SSet.{u}).δ j (stdSimplex.objEquiv.symm (𝟙 _)) =
      stdSimplex.obj₀Equiv.symm j.rev := fun j => by
    refine SSet.stdSimplex.ext (n := 1) _ _ fun c => ?_
    fin_cases j <;> fin_cases c <;> rfl
  have hlv : ∀ (c : Fin 2), l.app _ (stdSimplex.obj₀Equiv.symm c) =
      if c = 0 then homEquiv' A _ (f ≫ σ) else homEquiv' A _ i := fun c => by
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) (⟨stdSimplex.obj₀Equiv.symm c,
      by rw [boundary_obj_eq_univ 0 1]; trivial⟩ :
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌)) hl
    refine h.trans ?_
    change (if c = (0 : Fin 2) then _ else _) = _
    split_ifs <;> exact (congrArg (fun t => (sHom A (pullback f e₀)).map t _)
      (Subsingleton.elim (α := op ⦋0⦌ ⟶ op ⦋0⦌) _ (𝟙 _))).trans (Functor.map_id_apply _ _ _)
  have hedge : ∀ j : Fin 2, (sHom A A).δ j (SSet.yonedaEquiv (l ≫ eHomWhiskerLeft SSet A q)) =
      (eHomWhiskerLeft SSet A q).app _ (if j.rev = 0 then homEquiv' A _ (f ≫ σ)
        else homEquiv' A _ i) := fun j => by
    refine ((NatTrans.naturality_apply (l ≫ eHomWhiskerLeft SSet A q)
      (SimplexCategory.δ j).op _).symm).trans ?_
    exact congrArg ((eHomWhiskerLeft SSet A q).app _)
      ((congrArg (l.app _) (hvertex j)).trans (hlv _))
  refine ⟨σ ≫ q, SSet.yonedaEquiv (l ≫ eHomWhiskerLeft SSet A q), t, ?_, ?_, ?_, ?_⟩
  · rw [hedge 1]
    exact (show _ = homEquiv' A A ((f ≫ σ) ≫ q) from Functor.functorHom_ext fun _ _ => rfl).trans
      (congrArg (homEquiv' A A) (Category.assoc _ _ _))
  · rw [hedge 0]
    exact (show _ = homEquiv' A A (i ≫ q) from Functor.functorHom_ext fun _ _ => rfl).trans
      (congrArg (homEquiv' A A) hiq)
  · rw [hend, hvertex, powerHomEquiv_app_vertex, hσf]
    rfl
  · rw [hend, hvertex, powerHomEquiv_app_vertex, Category.assoc]
    exact congrArg (homEquiv' B B) hσ

/-- **A weak equivalence of cofibrant algebras is invertible in the coherent nerve.** -/
theorem isInvertibleEdge_of_weakEquivalence {X Y : Cofibrant k} (f : X ⟶ Y)
    (hf : ProductDiagram.simplicialWeakEquivalences k f.hom) :
    SSet.IsInvertibleEdge (SimplicialNerve (Cofibrant k))
      ((ofNerve (Cofibrant k)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  obtain ⟨g, s, t, hs₁, hs₀, ht₁, ht₀⟩ := exists_homotopyInverse X.property Y.property f.hom
    (isWeakEquivalence_underlying_map hf)
  have := kanComplex_sHom_cofibrant k X X
  have := kanComplex_sHom_cofibrant k Y Y
  obtain ⟨s'⟩ := SSet.KanHomotopy.exists_edge_symm (SSet.Edge.mk (X := sHom X X) s hs₁ hs₀)
  obtain ⟨t'⟩ := SSet.KanHomotopy.exists_edge_symm (SSet.Edge.mk (X := sHom Y Y) t ht₁ ht₀)
  obtain ⟨e, he, ⟨I⟩⟩ := exists_invStruct_of_homotopies f (ObjectProperty.homMk g)
    s'.edge s'.src_eq s'.tgt_eq t'.edge t'.src_eq t'.tgt_eq
  exact he ▸ ⟨I.ofEq rfl⟩

end DerivedGeometry.SimplicialAlgebra
