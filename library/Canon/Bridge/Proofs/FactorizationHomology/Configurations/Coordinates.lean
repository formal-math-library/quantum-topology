/-
Morphisms of planes in the coordinates of comodules.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.Fibres
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Split

/-!
# Morphisms of planes as tensor products over their fibres

When the partitions of planes associate, commute and absorb the empty part, the values of subsets
of planes in comodules multiply like the tensor product, and every morphism of families of planes
is, in the coordinates, the tensor product over the fibres of its indices, compatibly with
identities and composites.

## Main definitions

* `PlanesProduct.subsetTensor`: the values of subsets of planes.
* `PlanesProduct.coordsInv`: the coordinates, backwards.
* `PlanesProduct.reading`: the isomorphism of a morphism of planes with the tensor products over
  the fibres.

## Main results

* `PlanesProduct.reading_id`, `PlanesProduct.reading_comp`: identities and composites.
-/

universe w u v u'

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {hC : ContinuousComp (Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false))}
  {P : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) → Prop}
  {F : DiskFunctor.{v, u'} hC P} {hP : ∀ n, P (planes.{u} n)}
  {k : Type w} [Field k] {H : Type w} [CommRing H] [HopfAlgebra k H]
  {hF : PlanesLaws F hP} {u : F.obj (planesObj hP 1) ⥤ Comod.{w, w, w} k H} [u.IsEquivalence]

section Aux

variable {D D' : Type*} [Category D] [Category D']

theorem reading_comp_aux (G : D' ⥤ D) {A B C O M N X : D} {Y Z W V : D'} {r'' : A ⟶ B}
    {c : B ⟶ C} {e : C ⟶ O} {e'' : B ⟶ M} {υ : M ⟶ O} {k'' : A ⟶ N} {f'' : N ⟶ M}
    {υ' : N ⟶ G.obj V} {f : V ⟶ W} {mc : A ⟶ X} {k' : X ⟶ G.obj Y} {k : Y ⟶ V} {J : D}
    {a : X ⟶ J} {r' : J ⟶ C} {k'c : J ⟶ G.obj Z} {ez : Z ⟶ W} {g : G.obj W ⟶ O} {r : Y ⟶ Z}
    (h₁ : r'' ≫ e'' = k'' ≫ f'') (h₂ : c ≫ e = e'' ≫ υ) (h₃ : f'' ≫ υ = υ' ≫ G.map f ≫ g)
    (h₄ : k'' ≫ υ' = mc ≫ k' ≫ G.map k) (h₅ : r' ≫ e = k'c ≫ G.map ez ≫ g)
    (h₆ : a ≫ k'c = k' ≫ G.map r) (h₇ : r ≫ ez = k ≫ f) :
    (r'' ≫ c) ≫ e = (mc ≫ a ≫ r') ≫ e := by
  rw [Category.assoc, h₂, reassoc_of% h₁, h₃, reassoc_of% h₄, Category.assoc, Category.assoc, h₅,
    reassoc_of% h₆, ← G.map_comp_assoc, ← G.map_comp_assoc, h₇]

theorem squares_aux {A A' B B' C C' O O' : D} {t₀ : A ⟶ A'} {t₁ : B ⟶ B'} {t₂ : C ⟶ C'}
    {t₃ : O ⟶ O'} {k : A ⟶ B} {k' : A' ⟶ B'} {f : B ⟶ C} {f' : B' ⟶ C'} {i : C ⟶ O}
    {i' : C' ⟶ O'} (h₁ : t₀ ≫ k' = k ≫ t₁) (h₂ : t₁ ≫ f' = f ≫ t₂) (h₃ : t₂ ≫ i' = i ≫ t₃) :
    t₀ ≫ k' ≫ f' ≫ i' = (k ≫ f ≫ i) ≫ t₃ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

theorem cancel_aux {A B C O : D} {k : A ⟶ B} {f : B ⟶ C} {i : C ⟶ O} {j : O ⟶ C}
    (h : i ≫ j = 𝟙 C) : (k ≫ f ≫ i) ≫ j = k ≫ f := by
  simp only [Category.assoc, h, Category.comp_id]

theorem reading_id_aux {A B O M N : D} {r : A ⟶ B} {c : B ⟶ N} {e : N ⟶ O} {e'' : B ⟶ M}
    {υ : M ⟶ O} {K : D} {k : A ⟶ K} {f : K ⟶ M} {L : D} {υ' : K ⟶ L} {ey : L ⟶ O}
    {m : A ⟶ L} (h₁ : r ≫ e'' = k ≫ f) (h₂ : c ≫ e = e'' ≫ υ) (h₃ : f ≫ υ = υ' ≫ ey)
    (h₄ : k ≫ υ' = m) : (r ≫ c) ≫ e = m ≫ ey := by
  rw [Category.assoc, h₂, reassoc_of% h₁, h₃, reassoc_of% h₄]

end Aux

namespace PlanesProduct

variable (Q : PlanesProduct hF u) {l m n : ℕ}

theorem mem_preimageFinset (f : Fin l → Option (Fin m)) (S : Finset (Fin m)) (i : Fin l) :
    i ∈ preimageFinset f S ↔ ∃ j ∈ S, f i = some j := by
  simp [preimageFinset]

theorem mem_preimageFinset_singleton (f : Fin l → Option (Fin m)) (j : Fin m) (i : Fin l) :
    i ∈ preimageFinset f {j} ↔ f i = some j := by
  simp [preimageFinset]

variable
  (h₃ : ∀ y : Fin 3 → Comod.{w, w, w} k H,
    (Q.split Finset.univ {0, 1} {2} (by decide) (by decide)).hom.app y ≫
        ((Q.split {0, 1} {0} {1} (by decide) (by decide)).hom.app y ▷ _) ≫ (α_ _ _ _).hom =
      (Q.split Finset.univ {0} {1, 2} (by decide) (by decide)).hom.app y ≫
        (_ ◁ (Q.split {1, 2} {1} {2} (by decide) (by decide)).hom.app y))
  (h₂ : ∀ y : Fin 2 → Comod.{w, w, w} k H,
    (Q.split Finset.univ {0} {1} (by decide) (by decide)).hom.app y ≫ (β_ _ _).hom =
      (Q.split Finset.univ {1} {0} (by decide) (by decide)).hom.app y)
  (h₁ : ∀ y : Fin 1 → Comod.{w, w, w} k H,
    (Q.split {0} {0} ∅ (by decide) (by decide)).hom.app y ≫ (_ ◁ (Q.empty ∅ rfl).hom.app y) ≫
      (ρ_ _).hom = 𝟙 _)

/-- The values of the subsets of planes multiply like the tensor product. -/
def subsetTensor : SubsetTensor k H where
  value := hF.value u
  single := single hF u
  empty := Q.empty
  split := Q.split
  substitute f S := hF.subst u f (fun j => preimageFinset f {j}) (mem_preimageFinset_singleton f) S
    (preimageFinset f S) (mem_preimageFinset f S)
  split_assoc R AB BC A B C e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ x :=
    Q.split_assoc h₃ R AB BC A B C e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ x
  split_comm R A B h e h' e' x := Q.split_comm h₂ R A B h e h' e' x
  split_empty R E hE h e x := Q.split_empty h₁ R E hE h e x
  substitute_single f j x := subst_single f _ (mem_preimageFinset_singleton f) j _ x
  substitute_empty f x := Q.subst_empty f _ (mem_preimageFinset_singleton f) ∅ rfl _ _
    (preimageFinset_empty f) x
  substitute_split f S A B h e x :=
    (Q.subst_split f _ (mem_preimageFinset_singleton f) S A B h e _ _ _ _
      (mem_preimageFinset f A) (mem_preimageFinset f B) x).trans
      (congrArg (_ ≫ ·) (MonoidalCategory.tensorHom_def _ _))


/-- Substitution takes pure tensors to pure tensors, whatever its subset is called. -/
theorem subst_pure (f : Fin l → Option (Fin m)) (Rs : Fin m → Finset (Fin l))
    (hRs : ∀ j i, i ∈ Rs j ↔ f i = some j) (S : Finset (Fin m)) (R : Finset (Fin l))
    (hR : ∀ i, i ∈ R ↔ ∃ j ∈ S, f i = some j) (x : Fin l → Comod.{w, w, w} k H)
    (v : ∀ i, (x i).carrier) :
    Comod.Hom.toLinearMap ((hF.subst u f Rs hRs S R hR).hom.app x) ((Q.subsetTensor h₃ h₂ h₁).pure x v R) =
      (Q.subsetTensor h₃ h₂ h₁).pure ((Functor.pi' fun j => hF.value u (Rs j)).obj x) (fun j => (Q.subsetTensor h₃ h₂ h₁).pure x v (Rs j))
        S := by
  obtain rfl : Rs = fun j => preimageFinset f {j} := funext fun j => Finset.ext fun i =>
    (hRs j i).trans (mem_preimageFinset_singleton f j i).symm
  obtain rfl : R = preimageFinset f S := Finset.ext fun i =>
    (hR i).trans (mem_preimageFinset f S i).symm
  exact (Q.subsetTensor h₃ h₂ h₁).substitute_pure f x v S

/-- The coordinates of a family of planes, backwards. -/
def coordsInv (u : F.obj (planesObj hP 1) ⥤ Comod.{w, w, w} k H) [u.IsEquivalence]
    (hF : PlanesLaws F hP) (n : ℕ) :
    (Fin n → Comod.{w, w, w} k H) ⥤ F.obj (planesObj hP n) :=
  haveI := hF.isEquivalence_planesCoords u n
  (planesCoords u n).inv

/-- The variables are the coordinates of the planes they give. -/
def coordsCounit (hF : PlanesLaws F hP) (u : F.obj (planesObj hP 1) ⥤ Comod.{w, w, w} k H)
    [u.IsEquivalence] (n : ℕ) : coordsInv u hF n ⋙ planesCoords u n ≅ 𝟭 _ :=
  haveI := hF.isEquivalence_planesCoords u n
  (planesCoords u n).asEquivalence.counitIso

section Reading

variable (φ : planes.{u} l ⟶ planes.{u} n) (σ : Fin l → Fin n)
  (hσ : ∀ a, Fam.Hom.index φ a = some (σ a))

/-- A morphism of planes in the coordinates, after them. -/
def readingCoords : (coordsInv u hF l ⋙ planesMap F hP φ) ⋙ planesCoords u n ≅
    ((Q.subsetTensor h₃ h₂ h₁).fibreValue σ ⋙ coordsInv u hF n) ⋙ planesCoords u n :=
  NatIso.ofComponents
    (fun y => (hF.kappa u (f := fun i => some (σ i))
          (Rs := fun j => preimageFinset (fun i => some (σ i)) {j})
          (mem_preimageFinset_singleton _) φ hσ).app ((coordsInv u hF l).obj y) ≪≫
        ((Q.subsetTensor h₃ h₂ h₁).fibreValue σ).mapIso ((coordsCounit hF u l).app y) ≪≫
          ((coordsCounit hF u n).app (((Q.subsetTensor h₃ h₂ h₁).fibreValue σ).obj y)).symm)
    fun {_ _} t => squares_aux
      ((hF.kappa u (f := fun i => some (σ i))
        (Rs := fun j => preimageFinset (fun i => some (σ i)) {j})
        (mem_preimageFinset_singleton _) φ hσ).hom.naturality _)
      ((Functor.map_comp _ _ _).symm.trans ((congrArg ((Q.subsetTensor h₃ h₂ h₁).fibreValue σ).map
        ((coordsCounit hF u l).hom.naturality t)).trans (Functor.map_comp _ _ _)))
      ((coordsCounit hF u n).inv.naturality _)

/-- A morphism of planes is, in the coordinates, the tensor product over its fibres. -/
def reading : coordsInv u hF l ⋙ planesMap F hP φ ≅ (Q.subsetTensor h₃ h₂ h₁).fibreValue σ ⋙ coordsInv u hF n :=
  haveI := hF.isEquivalence_planesCoords u n
  ((Functor.whiskeringRight _ _ _).obj (planesCoords u n)).preimageIso
    (Q.readingCoords h₃ h₂ h₁ φ σ hσ)

theorem map_reading (y : Fin l → Comod.{w, w, w} k H) :
    (planesCoords u n).map ((Q.reading h₃ h₂ h₁ φ σ hσ).hom.app y) ≫
        (coordsCounit hF u n).hom.app (((Q.subsetTensor h₃ h₂ h₁).fibreValue σ).obj y) =
      (hF.kappa u (f := fun i => some (σ i))
          (Rs := fun j => preimageFinset (fun i => some (σ i)) {j})
          (mem_preimageFinset_singleton _) φ hσ).hom.app ((coordsInv u hF l).obj y) ≫
        ((Q.subsetTensor h₃ h₂ h₁).fibreValue σ).map ((coordsCounit hF u l).hom.app y) := by
  have := hF.isEquivalence_planesCoords u n
  have e := congrArg (fun t => NatTrans.app t y)
    (((Functor.whiskeringRight (Fin l → Comod.{w, w, w} k H) _ _).obj
      (planesCoords u n)).map_preimage (Q.readingCoords h₃ h₂ h₁ φ σ hσ).hom)
  refine (congrArg (· ≫ _) (e : (planesCoords u n).map
    ((Q.reading h₃ h₂ h₁ φ σ hσ).hom.app y) = _)).trans ?_
  exact cancel_aux (Iso.inv_hom_id_app (coordsCounit hF u n) _)

end Reading

/-- The reading of an identity is the one of the pure tensors of single variables. -/
theorem reading_id (φ : planes.{u} n ⟶ planes.{u} n) (hφ : φ = 𝟙 _) (σ : Fin n → Fin n)
    (hσ : ∀ a, Fam.Hom.index φ a = some (σ a)) (υ : (Q.subsetTensor h₃ h₂ h₁).fibreValue σ ≅ 𝟭 _)
    (hυ : ∀ x v j, Comod.Hom.toLinearMap (υ.hom.app x j) ((Q.subsetTensor h₃ h₂ h₁).fibrePure σ x v j) = v j)
    (y : Fin n → Comod.{w, w, w} k H) :
    (Q.reading h₃ h₂ h₁ φ σ hσ).hom.app y ≫ (coordsInv u hF n).map (υ.hom.app y) =
      (eqToIso (congrArg (fun m => (F.map (planesObj hP n) (planesObj hP n)).obj ⟨m⟩) hφ) ≪≫
        F.mapId (planesObj hP n)).hom.app ((coordsInv u hF n).obj y) := by
  have := hF.isEquivalence_planesCoords u n
  subst hφ
  have hσ' : σ = id := funext fun a =>
    Option.some_injective _ (hσ a).symm
  subst hσ'
  have key : ∀ z, (hF.kappa u (f := fun i => some (id i))
      (Rs := fun j => preimageFinset (fun i => some (id i)) {j})
      (mem_preimageFinset_singleton _) (𝟙 (planes.{u} n)) hσ).hom.app z ≫
        υ.hom.app ((planesCoords u n).obj z) =
      (planesCoords u n).map ((F.mapId (planesObj hP n)).hom.app z) := fun z => funext fun j => by
    have general : ∀ (R : Finset (Fin n)) (_ : R = {j}) (χ : planes.{u} n ⟶ planes.{u} 1)
        (_ : χ = projectHom j) (w : 𝟙 _ ≫ projectHom j = χ) (hm : Marks χ R)
        (g : (hF.value u R).obj ((planesCoords u n).obj z) ⟶ (planesCoords u n).obj z j),
        (∀ v, Comod.Hom.toLinearMap g ((Q.subsetTensor h₃ h₂ h₁).pure _ v R) = v j) →
        (u.map ((planesComp (𝟙 _) (projectHom j) χ w).inv.app z) ≫
            (hF.valueIso u χ R hm).hom.app z) ≫ g =
          u.map ((planesMap F hP (projectHom j)).map ((F.mapId (planesObj hP n)).hom.app z)) := by
      rintro R rfl χ rfl w hm g hg
      obtain rfl : g = (single hF u j).hom.app _ := Comod.hom_ext ((Q.subsetTensor h₃ h₂ h₁).hom_ext _ _ fun v =>
        (hg v).trans ((Q.subsetTensor h₃ h₂ h₁).single_pure _ v j).symm)
      refine (Category.assoc _ _ _).trans ((congrArg (u.map ((planesComp (𝟙 (planes.{u} n))
        (projectHom j) (projectHom j) w).inv.app z) ≫ ·) (single_spec j z)).trans
          ((Category.comp_id _).trans ?_))
      refine congrArg u.map ?_
      refine (cancel_epi ((planesComp (F := F) (hP := hP) (𝟙 _) (projectHom j) _ w).app z).hom).1 ?_
      exact (Iso.hom_inv_id_app _ z).trans (F.mapId_comp (D := planesObj hP n) (D' := planesObj hP 1) (projectHom j) z).symm
    exact (congrArg (· ≫ υ.hom.app ((planesCoords u n).obj z) j) (hF.kappa_app u
      (f := fun i => some (id i)) (Rs := fun j => preimageFinset (fun i => some (id i)) {j})
      (mem_preimageFinset_singleton _) (𝟙 (planes.{u} n)) hσ z j)).trans
      (general (preimageFinset (fun i => some (id i)) {j}) (by ext i; simp [preimageFinset])
        (𝟙 _ ≫ projectHom j) (Category.id_comp _) rfl
        (marks_comp_projectHom hσ (mem_preimageFinset_singleton _ j))
        (υ.hom.app ((planesCoords u n).obj z) j) fun v => hυ _ v j)
  refine (planesCoords u n).map_injective ((cancel_mono ((coordsCounit hF u n).hom.app y)).1 ?_)
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ?_
  refine (reading_id_aux (Q.map_reading h₃ h₂ h₁ (𝟙 _) id hσ y)
    ((coordsCounit hF u n).hom.naturality (υ.hom.app y))
    (υ.hom.naturality ((coordsCounit hF u n).hom.app y)) (key _)).trans ?_
  exact congrArg (fun t => (planesCoords u n).map t ≫ _) (Category.id_comp _).symm

/-- The readings compose, substitution regrouping pure tensors. -/
theorem reading_comp (φ : planes.{u} l ⟶ planes.{u} m) (ψ : planes.{u} m ⟶ planes.{u} n)
    (χ : planes.{u} l ⟶ planes.{u} n) (hχ : φ ≫ ψ = χ) (σ : Fin l → Fin m) (σ' : Fin m → Fin n)
    (σ'' : Fin l → Fin n) (hσ : ∀ a, Fam.Hom.index φ a = some (σ a))
    (hσ' : ∀ a, Fam.Hom.index ψ a = some (σ' a)) (hσ'' : ∀ a, Fam.Hom.index χ a = some (σ'' a))
    (υ : (Q.subsetTensor h₃ h₂ h₁).fibreValue σ'' ≅ (Q.subsetTensor h₃ h₂ h₁).fibreValue σ ⋙ (Q.subsetTensor h₃ h₂ h₁).fibreValue σ')
    (hυ : ∀ x v j, Comod.Hom.toLinearMap (υ.hom.app x j) ((Q.subsetTensor h₃ h₂ h₁).fibrePure σ'' x v j) =
      (Q.subsetTensor h₃ h₂ h₁).fibrePure σ' _ ((Q.subsetTensor h₃ h₂ h₁).fibrePure σ x v) j)
    (y : Fin l → Comod.{w, w, w} k H) :
    (Q.reading h₃ h₂ h₁ χ σ'' hσ'').hom.app y ≫ (coordsInv u hF n).map (υ.hom.app y) =
      (planesComp φ ψ χ hχ).hom.app ((coordsInv u hF l).obj y) ≫
        (planesMap F hP ψ).map ((Q.reading h₃ h₂ h₁ φ σ hσ).hom.app y) ≫
          (Q.reading h₃ h₂ h₁ ψ σ' hσ').hom.app (((Q.subsetTensor h₃ h₂ h₁).fibreValue σ).obj y) := by
  have := hF.isEquivalence_planesCoords u n
  subst hχ
  let f : Fin l → Option (Fin m) := fun i => some (σ i)
  let g : Fin m → Option (Fin n) := fun i => some (σ' i)
  let h : Fin l → Option (Fin n) := fun i => some (σ'' i)
  have hh : ∀ i, h i = (f i).bind g := fun i => by
    refine (hσ'' i).symm.trans ((Fam.Hom.index_comp φ ψ i).trans ?_)
    rw [hσ i]
    exact hσ' (σ i)
  let Rs : Fin m → Finset (Fin l) := fun j => preimageFinset f {j}
  let Ts : Fin n → Finset (Fin m) := fun q => preimageFinset g {q}
  let Us : Fin n → Finset (Fin l) := fun q => preimageFinset h {q}
  have hU : ∀ q i, i ∈ Us q ↔ ∃ j ∈ Ts q, f i = some j := fun q i => by
    simp only [Us, Ts, mem_preimageFinset_singleton, hh, Option.bind_eq_some_iff]
    exact ⟨fun ⟨j, a, b⟩ => ⟨j, b, a⟩, fun ⟨j, b, a⟩ => ⟨j, a, b⟩⟩
  have key : ∀ z, (hF.kappa u (f := h) (Rs := Us) (mem_preimageFinset_singleton h) (φ ≫ ψ)
        hσ'').hom.app z ≫ υ.hom.app ((planesCoords u l).obj z) =
      (planesCoords u n).map ((planesComp φ ψ (φ ≫ ψ) rfl).hom.app z) ≫
        (hF.kappa u (f := g) (Rs := Ts) (mem_preimageFinset_singleton g) ψ hσ').hom.app
          ((planesMap F hP φ).obj z) ≫
          ((Q.subsetTensor h₃ h₂ h₁).fibreValue σ').map ((hF.kappa u (f := f) (Rs := Rs)
            (mem_preimageFinset_singleton f) φ hσ).hom.app z) := fun z => funext fun q => by
    have e : υ.hom.app ((planesCoords u l).obj z) q =
        (hF.subst u f Rs (mem_preimageFinset_singleton f) (Ts q) (Us q) (hU q)).hom.app
          ((planesCoords u l).obj z) :=
      Comod.hom_ext ((Q.subsetTensor h₃ h₂ h₁).hom_ext _ _ fun v => (hυ _ v q).trans
        (Q.subst_pure h₃ h₂ h₁ f Rs (mem_preimageFinset_singleton f) (Ts q) (Us q) (hU q) _ v).symm)
    exact (congrArg (_ ≫ ·) e).trans (hF.kappa_comp u f g h (mem_preimageFinset_singleton f)
      (mem_preimageFinset_singleton g) (mem_preimageFinset_singleton h) hU φ hσ ψ hσ' hσ'' z q)
  refine (planesCoords u n).map_injective
    ((cancel_mono ((coordsCounit hF u n).hom.app _)).1 ?_)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact reading_comp_aux ((Q.subsetTensor h₃ h₂ h₁).fibreValue σ') (g := 𝟙 _)
    (Q.map_reading h₃ h₂ h₁ (φ ≫ ψ) σ'' hσ'' y)
    ((coordsCounit hF u n).hom.naturality (υ.hom.app y))
    ((υ.hom.naturality ((coordsCounit hF u l).hom.app y)).trans
      (congrArg (_ ≫ ·) (Category.comp_id _).symm))
    (key _)
    ((Q.map_reading h₃ h₂ h₁ ψ σ' hσ' _).trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
    ((hF.kappa u (f := g) (Rs := Ts) (mem_preimageFinset_singleton g) ψ hσ').hom.naturality
      ((Q.reading h₃ h₂ h₁ φ σ hσ).hom.app y))
    (Q.map_reading h₃ h₂ h₁ φ σ hσ y)

end PlanesProduct

end FactorizationHomology.Bridge
