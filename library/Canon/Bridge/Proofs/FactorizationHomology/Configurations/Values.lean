/-
The values of morphisms of families of planes in the variables of one plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Canonical
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Values on subsets of the planes

Let a functor on families satisfy the laws of families of planes and let `u` be an equivalence on
the value of one plane.  Projections make the value of `n` planes `n` variables, every subset of
planes gets the functor of a morphism to one plane that keeps it, and composition becomes
substitution.

## Main definitions

* `PlanesLaws.coords`: the variables of a family of planes.
* `PlanesLaws.value`: the functor of a subset of planes.
* `PlanesLaws.valueIso`, `PlanesLaws.kappa`: the isomorphisms of the morphisms of planes.
* `PlanesLaws.subst`: substitution.

## Main results

* `PlanesLaws.subst_valueIso`: substitution is read from any morphisms with the indices.
* `PlanesLaws.subst_assoc`: substitution is associative.
-/

universe u v u' vE uE

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set Topology

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

section Descent

variable {A B C : Type*} [Category A] [Category B] [Category C] (G : A ⥤ B) [G.IsEquivalence]

/-- An isomorphism after an equivalence comes from one. -/
def descendIso {P Q : B ⥤ C} (e : G ⋙ P ≅ G ⋙ Q) : P ≅ Q :=
  ((Functor.whiskeringLeft A B C).obj G).preimageIso e

theorem descendIso_app {P Q : B ⥤ C} (e : G ⋙ P ≅ G ⋙ Q) (y : A) :
    (descendIso G e).hom.app (G.obj y) = e.hom.app y :=
  congrArg (fun a => NatTrans.app a y)
    (((Functor.whiskeringLeft A B C).obj G).map_preimage e.hom)

theorem ext_of_equivalence {P Q : B ⥤ C} {a b : P ⟶ Q}
    (h : ∀ y, a.app (G.obj y) = b.app (G.obj y)) : a = b :=
  ((Functor.whiskeringLeft A B C).obj G).map_injective (NatTrans.ext (funext h))

end Descent

/-- The subset of planes that a morphism to one plane keeps. -/
def Marks {l : ℕ} (φ : planes.{u} l ⟶ planes.{u} 1) (R : Finset (Fin l)) : Prop :=
  ∀ i, Fam.Hom.index φ i = if i ∈ R then some 0 else none

theorem Marks.index_eq {l : ℕ} {φ ψ : planes.{u} l ⟶ planes.{u} 1} {R : Finset (Fin l)}
    (h : Marks φ R) (h' : Marks ψ R) (i : Fin l) : Fam.Hom.index φ i = Fam.Hom.index ψ i :=
  (h i).trans (h' i).symm

theorem ne_of_standardMap {i i' : ℕ} (h : i ≠ i') (z w : ℂ) :
    (3 * i : ℂ) + squeeze 1 z ≠ (3 * i' : ℂ) + squeeze 1 w := fun e => by
  have h1 : (3 : ℝ) ≤ ‖(3 * i : ℂ) - 3 * i'‖ := by
    rw [← mul_sub, norm_mul, Complex.norm_ofNat]
    refine le_mul_of_one_le_right (by norm_num) ?_
    have hz : ((i : ℤ) - i') ≠ 0 := by omega
    have : (1 : ℝ) ≤ |((i : ℝ) - i')| := by exact_mod_cast Int.one_le_abs hz
    refine this.trans (le_of_eq ?_)
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  have h2 : (3 * i : ℂ) - 3 * i' = squeeze 1 w - squeeze 1 z := by linear_combination e
  rw [h2] at h1
  linarith [norm_sub_le (squeeze 1 w) (squeeze 1 z), norm_squeeze_one_lt z, norm_squeeze_one_lt w]

/-- A morphism of families of planes with given indices. -/
def markHom {l n : ℕ} (f : Fin l → Option (Fin n)) : planes.{u} l ⟶ planes.{u} n :=
  planesHomOfMaps f (g := fun i z => (3 * (i : ℕ) : ℂ) + squeeze 1 z)
    (fun _ => isPlaneEmbedding_squeeze_one.const_add _)
    fun _ _ _ hne _ _ => ne_of_standardMap (Fin.val_ne_of_ne hne)

theorem index_markHom {l n : ℕ} (f : Fin l → Option (Fin n)) (i : Fin l) :
    Fam.Hom.index (markHom.{u} f) i = f i :=
  index_planesHomOfMaps _ _ _ i

theorem marks_markHom {l : ℕ} (R : Finset (Fin l)) :
    Marks (markHom.{u} fun i => if i ∈ R then some (0 : Fin 1) else none) R :=
  index_markHom _

/-- The set of the indices sent to a given one. -/
theorem marks_comp_projectHom {l m : ℕ} {f : Fin l → Option (Fin m)}
    {a : planes.{u} l ⟶ planes.{u} m} (ha : ∀ i, Fam.Hom.index a i = f i) {j : Fin m}
    {R : Finset (Fin l)} (hR : ∀ i, i ∈ R ↔ f i = some j) : Marks (a ≫ projectHom j) R :=
  fun i => (index_comp_projectHom a j i).trans (if_congr (by rw [ha, hR]) rfl rfl)

theorem marks_projectHom {n : ℕ} (j : Fin n) : Marks (projectHom.{u} j) {j} := fun i =>
  (index_projectHom j i).trans (if_congr Finset.mem_singleton.symm rfl rfl)

theorem marks_comp {l m : ℕ} {f : Fin l → Option (Fin m)} {a : planes.{u} l ⟶ planes.{u} m}
    (ha : ∀ i, Fam.Hom.index a i = f i) {b : planes.{u} m ⟶ planes.{u} 1} {S : Finset (Fin m)}
    (hb : Marks b S) {R : Finset (Fin l)} (hR : ∀ i, i ∈ R ↔ ∃ j ∈ S, f i = some j) :
    Marks (a ≫ b) R := fun i => by
  refine (Fam.Hom.index_comp a b i).trans ?_
  rw [ha]
  rcases hf : f i with _ | j
  · rw [if_neg (by simp [hR, hf])]
    rfl
  · exact (hb j).trans (if_congr ⟨fun h => (hR i).2 ⟨j, h, hf⟩, fun h => by
      obtain ⟨j', hj', hj⟩ := (hR i).1 h
      exact (Option.some.inj (hf.symm.trans hj)) ▸ hj'⟩ rfl rfl)

variable {hC : ContinuousComp (Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false))}
  {P : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) → Prop}
  {F : DiskFunctor.{v, u'} hC P} {hP : ∀ n, P (planes.{u} n)} (hF : PlanesLaws F hP)
  {E : Type uE} [Category.{vE} E] (u : F.obj (planesObj hP 1) ⥤ E) [u.IsEquivalence]

/-- The comparison for a composite of morphisms of families of planes. -/
abbrev planesComp {l m n : ℕ} (a : planes.{u} l ⟶ planes.{u} m)
    (b : planes.{u} m ⟶ planes.{u} n) (c : planes.{u} l ⟶ planes.{u} n) (w : a ≫ b = c) :
    planesMap F hP c ≅ planesMap F hP a ⋙ planesMap F hP b :=
  F.mapComp (D := planesObj hP l) (D' := planesObj hP m) (D'' := planesObj hP n) a b c w

/-- The variables of a family of planes. -/
abbrev planesCoords (n : ℕ) : F.obj (planesObj hP n) ⥤ (Fin n → E) :=
  (Functor.pi' fun j : Fin n => planesMap F hP (projectHom j)) ⋙ Functor.pi fun _ => u

namespace PlanesLaws

include hF in
theorem isEquivalence_planesCoords (n : ℕ) : (planesCoords u n).IsEquivalence :=
  haveI := hF.isEquivalence_projections n
  inferInstance

variable {l m n : ℕ}

/-- The functor of a subset of planes. -/
def value (hF : PlanesLaws F hP) (R : Finset (Fin l)) : (Fin l → E) ⥤ E :=
  haveI := hF.isEquivalence_planesCoords u l
  (planesCoords u l).inv ⋙
    planesMap F hP (markHom fun i => if i ∈ R then some (0 : Fin 1) else none) ⋙ u

/-- The isomorphism of a morphism to one plane with the functor of the planes it keeps. -/
def valueIso (φ : planes.{u} l ⟶ planes.{u} 1) (R : Finset (Fin l)) (h : Marks φ R) :
    planesMap F hP φ ⋙ u ≅ planesCoords u l ⋙ hF.value u R :=
  haveI := hF.isEquivalence_planesCoords u l
  Functor.isoWhiskerRight (hF.canon φ _ (h.index_eq (marks_markHom R))) u ≪≫
    NatIso.ofComponents
      (fun y => (planesMap F hP (markHom fun i => if i ∈ R then some (0 : Fin 1) else none) ⋙
        u).mapIso ((planesCoords u l).asEquivalence.unitIso.app y))
      (fun {y y'} g => by
        refine ((Functor.map_comp _ _ _).symm.trans ?_).trans (Functor.map_comp _ _ _)
        exact congrArg (planesMap F hP (markHom fun i =>
          if i ∈ R then some (0 : Fin 1) else none) ⋙ u).map
            ((planesCoords u l).asEquivalence.unitIso.hom.naturality g))

theorem valueIso_app (φ : planes.{u} l ⟶ planes.{u} 1) (R : Finset (Fin l)) (h : Marks φ R)
    (y : F.obj (planesObj hP l)) :
    (hF.valueIso u φ R h).hom.app y =
      u.map ((hF.canon φ _ (h.index_eq (marks_markHom R))).hom.app y) ≫
        (haveI := hF.isEquivalence_planesCoords u l
        (planesMap F hP (markHom fun i => if i ∈ R then some (0 : Fin 1) else none) ⋙ u).map
          ((planesCoords u l).asEquivalence.unitIso.hom.app y)) :=
  rfl

/-- The isomorphisms of two morphisms that keep the same planes differ by the canonical one. -/
@[reassoc]
theorem valueIso_canon (φ ψ : planes.{u} l ⟶ planes.{u} 1) (R : Finset (Fin l)) (h : Marks φ R)
    (h' : Marks ψ R) (y : F.obj (planesObj hP l)) :
    u.map ((hF.canon φ ψ (h.index_eq h')).hom.app y) ≫ (hF.valueIso u ψ R h').hom.app y =
      (hF.valueIso u φ R h).hom.app y := by
  rw [valueIso_app, valueIso_app]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((u.map_comp _ _).symm.trans
    (congrArg u.map (congrArg (fun t => t.app y)
      (hF.canon_trans φ ψ _ _ _ (h.index_eq (marks_markHom R)))))))

section Kappa

variable {f : Fin l → Option (Fin m)} {Rs : Fin m → Finset (Fin l)}
  (hRs : ∀ j i, i ∈ Rs j ↔ f i = some j) (a : planes.{u} l ⟶ planes.{u} m)
  (ha : ∀ i, Fam.Hom.index a i = f i)

/-- The isomorphism of a morphism of families of planes with the functors of its fibres. -/
def kappa : planesMap F hP a ⋙ planesCoords u m ≅
    planesCoords u l ⋙ Functor.pi' fun j => hF.value u (Rs j) :=
  NatIso.ofComponents
    (fun y => Pi.isoMk fun j =>
      u.mapIso ((planesComp a (projectHom j) _ rfl).symm.app y) ≪≫
        (hF.valueIso u (a ≫ projectHom j) (Rs j) (marks_comp_projectHom ha (hRs j))).app y)
    (fun {y y'} g => funext fun j => by
      refine Eq.trans (b := u.map ((planesMap F hP (projectHom j)).map
        ((planesMap F hP a).map g)) ≫ u.map ((planesComp a (projectHom j) _ rfl).inv.app y') ≫
        (hF.valueIso u (a ≫ projectHom j) (Rs j) (marks_comp_projectHom ha (hRs j))).hom.app y')
        rfl ?_
      rw [← u.map_comp_assoc]
      erw [(planesComp a (projectHom j) _ rfl).inv.naturality g]
      rw [u.map_comp, Category.assoc]
      erw [(hF.valueIso u (a ≫ projectHom j) (Rs j)
        (marks_comp_projectHom ha (hRs j))).hom.naturality g]
      exact (Category.assoc _ _ _).symm)

theorem kappa_app (y : F.obj (planesObj hP l)) (j : Fin m) :
    (hF.kappa u hRs a ha).hom.app y j =
      u.map ((planesComp a (projectHom j) _ rfl).inv.app y) ≫
        (hF.valueIso u (a ≫ projectHom j) (Rs j) (marks_comp_projectHom ha (hRs j))).hom.app y :=
  rfl

/-- The isomorphisms of two morphisms with the same indices differ by the canonical one. -/
theorem kappa_canon (a' : planes.{u} l ⟶ planes.{u} m) (ha' : ∀ i, Fam.Hom.index a' i = f i)
    (h) (y : F.obj (planesObj hP l)) :
    (planesCoords u m).map ((hF.canon a a' h).hom.app y) ≫ (hF.kappa u hRs a' ha').hom.app y =
      (hF.kappa u hRs a ha).hom.app y := by
  funext j
  show u.map ((planesMap F hP (projectHom j)).map ((hF.canon a a' h).hom.app y)) ≫
    (hF.kappa u hRs a' ha').hom.app y j = _
  have hc : ∀ i, Fam.Hom.index (a ≫ projectHom j) i = Fam.Hom.index (a' ≫ projectHom j) i :=
    (marks_comp_projectHom ha (hRs j)).index_eq (marks_comp_projectHom ha' (hRs j))
  rw [kappa_app, kappa_app]
  refine ((Category.assoc _ _ _).symm.trans ?_).trans (congrArg (u.map _ ≫ ·)
    (hF.valueIso_canon u (a ≫ projectHom j) (a' ≫ projectHom j) (Rs j)
      (marks_comp_projectHom ha (hRs j)) (marks_comp_projectHom ha' (hRs j)) y))
  refine (congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)
  refine (u.map_comp _ _).symm.trans ((congrArg u.map ?_).trans (u.map_comp _ _))
  have h1 := hF.canon_postcomp (projectHom j) rfl rfl hc h y
  refine (cancel_epi ((planesComp a (projectHom j) _ rfl).app y).hom).1 ?_
  erw [Iso.hom_inv_id_app_assoc, ← reassoc_of% h1, Iso.hom_inv_id_app]
  exact Category.comp_id _

end Kappa

section Subst

variable (f : Fin l → Option (Fin m)) (Rs : Fin m → Finset (Fin l))
  (hRs : ∀ j i, i ∈ Rs j ↔ f i = some j) (S : Finset (Fin m)) (R : Finset (Fin l))
  (hR : ∀ i, i ∈ R ↔ ∃ j ∈ S, f i = some j)

/-- Substitution: the functor of the planes over a subset is that of the subset, applied to the
functors of the fibres. -/
def subst : hF.value u R ≅ (Functor.pi' fun j => hF.value u (Rs j)) ⋙ hF.value u S :=
  haveI := hF.isEquivalence_planesCoords u l
  descendIso (planesCoords u l)
    ((hF.valueIso u (markHom f ≫ markHom fun j => if j ∈ S then some (0 : Fin 1) else none) R
        (marks_comp (index_markHom f) (marks_markHom S) hR)).symm ≪≫
      Functor.isoWhiskerRight (planesComp (markHom f) _ _ rfl) u ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (hF.valueIso u _ S (marks_markHom S)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (hF.kappa u hRs (markHom f) (index_markHom f)) _ ≪≫
      Functor.associator _ _ _)

/-- Substitution is read from any morphisms with the indices. -/
@[reassoc]
theorem subst_valueIso (a : planes.{u} l ⟶ planes.{u} m) (ha : ∀ i, Fam.Hom.index a i = f i)
    (b : planes.{u} m ⟶ planes.{u} 1) (hb : Marks b S) (c : planes.{u} l ⟶ planes.{u} 1)
    (w : a ≫ b = c) (hc : Marks c R) (y : F.obj (planesObj hP l)) :
    (hF.valueIso u c R hc).hom.app y ≫
        (hF.subst u f Rs hRs S R hR).hom.app ((planesCoords u l).obj y) =
      u.map ((planesComp a b c w).hom.app y) ≫
        (hF.valueIso u b S hb).hom.app ((planesMap F hP a).obj y) ≫
          (hF.value u S).map ((hF.kappa u hRs a ha).hom.app y) := by
  have := hF.isEquivalence_planesCoords u l
  set a₀ := markHom.{u} f
  set b₀ := markHom.{u} fun j => if j ∈ S then some (0 : Fin 1) else none
  have hb₀ : Marks b₀ S := marks_markHom S
  have hc₀ : Marks (a₀ ≫ b₀) R := marks_comp (index_markHom f) hb₀ hR
  have hc₁ : Marks (a ≫ b₀) R := marks_comp ha hb₀ hR
  have h₀ : ∀ i, Fam.Hom.index a i = Fam.Hom.index a₀ i :=
    fun i => (ha i).trans (index_markHom f i).symm
  rw [subst, descendIso_app]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]
  rw [← hF.valueIso_canon u c (a₀ ≫ b₀) R hc hc₀ y, Category.assoc, Iso.hom_inv_id_app_assoc,
    ← hF.kappa_canon u hRs a ha a₀ (index_markHom f) h₀ y, Functor.map_comp]
  -- move the canonical isomorphisms to the left
  have h1 : u.map ((hF.canon c (a ≫ b₀) (hc.index_eq hc₁)).hom.app y) ≫
      u.map ((planesComp a b₀ _ rfl).hom.app y) =
        u.map ((planesComp a b c w).hom.app y) ≫
          u.map ((hF.canon b b₀ (hb.index_eq hb₀)).hom.app ((planesMap F hP a).obj y)) := by
    rw [← u.map_comp, ← u.map_comp]
    exact congrArg u.map (hF.canon_precomp a w rfl (hc.index_eq hc₁) (hb.index_eq hb₀) y)
  have h2 : u.map ((hF.canon (a ≫ b₀) (a₀ ≫ b₀) (hc₁.index_eq hc₀)).hom.app y) ≫
      u.map ((planesComp a₀ b₀ _ rfl).hom.app y) =
        u.map ((planesComp a b₀ _ rfl).hom.app y) ≫
          u.map ((planesMap F hP b₀).map ((hF.canon a a₀ h₀).hom.app y)) := by
    rw [← u.map_comp, ← u.map_comp]
    exact congrArg u.map (hF.canon_postcomp b₀ rfl rfl (hc₁.index_eq hc₀) h₀ y)
  have h3 : u.map ((hF.canon c (a₀ ≫ b₀) (hc.index_eq hc₀)).hom.app y) =
      u.map ((hF.canon c (a ≫ b₀) (hc.index_eq hc₁)).hom.app y) ≫
        u.map ((hF.canon (a ≫ b₀) (a₀ ≫ b₀) (hc₁.index_eq hc₀)).hom.app y) := by
    rw [← u.map_comp, ← NatTrans.comp_app, hF.canon_trans]
  rw [h3, Category.assoc]
  erw [reassoc_of% h2, reassoc_of% h1]
  refine congrArg (_ ≫ ·) ?_
  have h4 := (hF.valueIso u b₀ S hb₀).hom.naturality ((hF.canon a a₀ h₀).hom.app y)
  have h5 := hF.valueIso_canon u b b₀ S hb hb₀ ((planesMap F hP a).obj y)
  erw [reassoc_of% h4, reassoc_of% h5]
  rfl

end Subst

/-- The isomorphism of a composite regroups, by substitution, those of the two morphisms. -/
theorem kappa_comp (f : Fin l → Option (Fin m)) (g : Fin m → Option (Fin n))
    (h : Fin l → Option (Fin n)) {Rs : Fin m → Finset (Fin l)}
    (hRs : ∀ j i, i ∈ Rs j ↔ f i = some j) {Ts : Fin n → Finset (Fin m)}
    (hTs : ∀ q j, j ∈ Ts q ↔ g j = some q) {Us : Fin n → Finset (Fin l)}
    (hUs : ∀ q i, i ∈ Us q ↔ h i = some q) (hU : ∀ q i, i ∈ Us q ↔ ∃ j ∈ Ts q, f i = some j)
    (a : planes.{u} l ⟶ planes.{u} m) (ha : ∀ i, Fam.Hom.index a i = f i)
    (b : planes.{u} m ⟶ planes.{u} n) (hb : ∀ j, Fam.Hom.index b j = g j)
    (hab : ∀ i, Fam.Hom.index (a ≫ b) i = h i) (y : F.obj (planesObj hP l)) (q : Fin n) :
    (hF.kappa u hUs (a ≫ b) hab).hom.app y q ≫
        (hF.subst u f Rs hRs (Ts q) (Us q) (hU q)).hom.app ((planesCoords u l).obj y) =
      u.map ((planesMap F hP (projectHom q)).map ((planesComp a b (a ≫ b) rfl).hom.app y)) ≫
        (hF.kappa u hTs b hb).hom.app ((planesMap F hP a).obj y) q ≫
          (hF.value u (Ts q)).map ((hF.kappa u hRs a ha).hom.app y) := by
  have hbq : Marks (b ≫ projectHom q) (Ts q) := marks_comp_projectHom hb (hTs q)
  have e7 := hF.subst_valueIso u f Rs hRs (Ts q) (Us q) (hU q) a ha (b ≫ projectHom q) hbq
    ((a ≫ b) ≫ projectHom q) (Category.assoc a b _).symm (marks_comp_projectHom hab (hUs q)) y
  have e8 := F.mapComp_assoc (D₀ := planesObj hP l) (D₁ := planesObj hP m) (D₂ := planesObj hP n)
    (D₃ := planesObj hP 1) a b (projectHom q) (a ≫ b) (b ≫ projectHom q)
    ((a ≫ b) ≫ projectHom q) rfl rfl rfl (Category.assoc a b _).symm y
  rw [kappa_app, kappa_app]
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e7)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans ?_).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm
  refine ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  refine ((u.map_comp _ _).symm.trans (congrArg u.map ?_)).trans (u.map_comp _ _)
  refine (cancel_epi ((planesComp (F := F) (hP := hP) (a ≫ b) (projectHom q) _ rfl).app y).hom).1 ?_
  erw [reassoc_of% e8, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- Substitution is associative. -/
theorem subst_assoc (f : Fin l → Option (Fin m)) (g : Fin m → Option (Fin n))
    (h : Fin l → Option (Fin n)) (hh : ∀ i, h i = (f i).bind g) (Rs : Fin m → Finset (Fin l))
    (hRs : ∀ j i, i ∈ Rs j ↔ f i = some j) (Ts : Fin n → Finset (Fin m))
    (hTs : ∀ q j, j ∈ Ts q ↔ g j = some q) (Us : Fin n → Finset (Fin l))
    (hUs : ∀ q i, i ∈ Us q ↔ h i = some q) (S : Finset (Fin n)) (T : Finset (Fin m))
    (hT : ∀ j, j ∈ T ↔ ∃ q ∈ S, g j = some q) (R : Finset (Fin l))
    (hR : ∀ i, i ∈ R ↔ ∃ j ∈ T, f i = some j) (hR' : ∀ i, i ∈ R ↔ ∃ q ∈ S, h i = some q)
    (hU : ∀ q i, i ∈ Us q ↔ ∃ j ∈ Ts q, f i = some j) (x : Fin l → E) :
    (hF.subst u f Rs hRs T R hR).hom.app x ≫
        (hF.subst u g Ts hTs S T hT).hom.app ((Functor.pi' fun j => hF.value u (Rs j)).obj x) =
      (hF.subst u h Us hUs S R hR').hom.app x ≫
        (hF.value u S).map (show (Functor.pi' fun q => hF.value u (Us q)).obj x ⟶ _ from
          fun q => (hF.subst u f Rs hRs (Ts q) (Us q) (hU q)).hom.app x) := by
  have := hF.isEquivalence_planesCoords u l
  let φ : (hF.value u R) ⟶ (Functor.pi' fun j => hF.value u (Rs j)) ⋙
      (Functor.pi' fun q => hF.value u (Ts q)) ⋙ hF.value u S :=
    (hF.subst u f Rs hRs T R hR).hom ≫
      Functor.whiskerLeft _ (hF.subst u g Ts hTs S T hT).hom
  let η : (Functor.pi' fun q => hF.value u (Us q)) ⟶
      (Functor.pi' fun j => hF.value u (Rs j)) ⋙ Functor.pi' fun q => hF.value u (Ts q) :=
    { app := fun x q => (hF.subst u f Rs hRs (Ts q) (Us q) (hU q)).hom.app x
      naturality := fun {x x'} t => funext fun q =>
        (hF.subst u f Rs hRs (Ts q) (Us q) (hU q)).hom.naturality t }
  let ψ : (hF.value u R) ⟶ (Functor.pi' fun j => hF.value u (Rs j)) ⋙
      (Functor.pi' fun q => hF.value u (Ts q)) ⋙ hF.value u S :=
    (hF.subst u h Us hUs S R hR').hom ≫ Functor.whiskerRight η _
  suffices e : φ = ψ from congrArg (fun t => NatTrans.app t x) e
  refine ext_of_equivalence (planesCoords u l) fun y => ?_
  let a := markHom.{u} f
  let b := markHom.{u} g
  let d := markHom.{u} fun q => if q ∈ S then some (0 : Fin 1) else none
  have hd : Marks d S := marks_markHom S
  have hbd : Marks (b ≫ d) T := marks_comp (index_markHom g) hd hT
  have hab : ∀ i, Fam.Hom.index (a ≫ b) i = h i := fun i => by
    refine (Fam.Hom.index_comp a b i).trans ?_
    rw [hh i, index_markHom f i, funext (index_markHom g)]
  have hc : Marks (a ≫ b ≫ d) R := marks_comp (index_markHom f) hbd hR
  refine (cancel_epi ((hF.valueIso u (a ≫ b ≫ d) R hc).app y).hom).1 ?_
  have e1 := hF.subst_valueIso u f Rs hRs T R hR a (index_markHom f) (b ≫ d) hbd (a ≫ b ≫ d) rfl
    hc y
  have e2 := hF.subst_valueIso u g Ts hTs S T hT b (index_markHom g) d hd (b ≫ d) rfl hbd
    ((planesMap F hP a).obj y)
  have e3 := hF.subst_valueIso u h Us hUs S R hR' (a ≫ b) hab d hd (a ≫ b ≫ d)
    (Category.assoc a b d) hc y
  show _ ≫ (hF.subst u f Rs hRs T R hR).hom.app _ ≫ (hF.subst u g Ts hTs S T hT).hom.app _ =
    _ ≫ (hF.subst u h Us hUs S R hR').hom.app _ ≫ (hF.value u S).map (η.app _)
  erw [reassoc_of% e1, reassoc_of% e3]
  -- naturality of the second substitution
  erw [(hF.subst u g Ts hTs S T hT).hom.naturality ((hF.kappa u hRs a (index_markHom f)).hom.app y),
    reassoc_of% e2]
  erw [← Functor.map_comp (hF.value u S), ← Functor.map_comp (hF.value u S)]
  -- associativity of the comparisons
  have e4 := F.mapComp_assoc (D₀ := planesObj hP l) (D₁ := planesObj hP m) (D₂ := planesObj hP n)
    (D₃ := planesObj hP 1) a b d (a ≫ b) (b ≫ d) (a ≫ b ≫ d) rfl rfl (Category.assoc a b d) rfl y
  have e5 := congrArg u.map e4
  rw [u.map_comp, u.map_comp] at e5
  erw [← reassoc_of% e5]
  have e6 := (hF.valueIso u d S hd).hom.naturality
    ((planesComp (F := F) (hP := hP) a b (a ≫ b) rfl).hom.app y)
  erw [reassoc_of% e6]
  refine congrArg (u.map _ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [← Functor.map_comp]
  refine congrArg (hF.value u S).map (funext fun q => ?_)
  exact (hF.kappa_comp u f g h hRs hTs hUs hU a (index_markHom f) b (index_markHom g) hab y q).symm

/-- Substitution into one plane takes its fibre. -/
theorem subst_single (f : Fin l → Option (Fin m)) (Rs : Fin m → Finset (Fin l))
    (hRs : ∀ j i, i ∈ Rs j ↔ f i = some j) (j : Fin m)
    (hR : ∀ i, i ∈ Rs j ↔ ∃ j' ∈ ({j} : Finset (Fin m)), f i = some j')
    (single : hF.value u {j} ≅ Pi.eval _ j)
    (hs : ∀ z, (hF.valueIso u (projectHom j) {j} (marks_projectHom j)).hom.app z ≫
      single.hom.app ((planesCoords u m).obj z) = 𝟙 _)
    (x : Fin l → E) :
    (hF.subst u f Rs hRs {j} (Rs j) hR).hom.app x ≫
      single.hom.app ((Functor.pi' fun j => hF.value u (Rs j)).obj x) = 𝟙 _ := by
  have := hF.isEquivalence_planesCoords u l
  suffices e : (hF.subst u f Rs hRs {j} (Rs j) hR).hom ≫ Functor.whiskerLeft _ single.hom =
      (𝟙 (hF.value u (Rs j)) : hF.value u (Rs j) ⟶ hF.value u (Rs j)) from
    congrArg (fun t => NatTrans.app t x) e
  refine ext_of_equivalence (planesCoords u l) fun y => ?_
  let a := markHom.{u} f
  have ha := index_markHom.{u} f
  refine (cancel_epi ((hF.valueIso u (a ≫ projectHom j) (Rs j)
    (marks_comp_projectHom ha (hRs j))).app y).hom).1 ?_
  have e1 := hF.subst_valueIso u f Rs hRs {j} (Rs j) hR a ha (projectHom j) (marks_projectHom j)
    _ rfl (marks_comp_projectHom ha (hRs j)) y
  show _ ≫ (hF.subst u f Rs hRs {j} (Rs j) hR).hom.app _ ≫ single.hom.app _ = _ ≫ 𝟙 _
  erw [reassoc_of% e1, single.hom.naturality ((hF.kappa u hRs a ha).hom.app y),
    reassoc_of% (hs ((planesMap F hP a).obj y))]
  show u.map _ ≫ 𝟙 _ ≫ (hF.kappa u hRs a ha).hom.app y j = _
  erw [Category.id_comp, kappa_app, ← u.map_comp_assoc, Iso.hom_inv_id_app, u.map_id,
    Category.id_comp, Category.comp_id]
  rfl

end PlanesLaws

end FactorizationHomology.Bridge

end
