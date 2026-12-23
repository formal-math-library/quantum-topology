/-
Cells of families with equal ends between arbitrary families of objects.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.UniversalOfAdjunction
import Canon.FusionFieldTheory.Proofs.Boundary.FamilyLift
import Canon.FusionFieldTheory.Proofs.Boundary.TwistedLabels
import Canon.Lemmas.CobordismGeneral.Values.AdjunctionReflect
import Canon.Lemmas.FusionFieldTheory.Powers.TwistedMates

/-!
# Cells of families with equal ends

Let a bicategory of families map to one of paths, which two pseudofunctors read at the ends in
the same way on families, and let cells of families be the cells of paths with equal ends. If two
different cells of paths whose ends correspond under given isomorphisms go both ways, so do two
different cells of families between arbitrary families, and they are kept by cyclic permutation of
a composite as soon as one of its factors has a right adjoint at one end.

## Main definitions and results

* `FusionFieldTheory.Boundary.SameEnds`: ends corresponding under isomorphisms.
* `FusionFieldTheory.Boundary.nontrivial_twisted_symm`: **the symmetry.**
* `FusionFieldTheory.Boundary.nontrivial_twisted_cyclic`: **the cyclic permutation.**
* `FusionFieldTheory.Boundary.exists_twisted_fixed`: a cell fixed by automorphisms.
-/

open CategoryTheory Bicategory
open FusionFieldTheory.Extension (homImage homImageComp homImageId homImageAdjunction
  idHomCompEquiv compHomIdEquiv)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe w₀ v₀ u₀ w₁ v₁ u₁ w₂ v₂ u₂

section Ends

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C'] (A B : C ⥤ C')

/-- The images of a morphism under two functors correspond under isomorphisms of those of its
ends. -/
def SameEnds {g h : C} (c : A.obj g ≅ B.obj g) (d : A.obj h ≅ B.obj h) (γ : g ⟶ h) : Prop :=
  A.map γ ≫ d.hom = c.hom ≫ B.map γ

variable {A B} {g h g' h' : C} {c : A.obj g ≅ B.obj g} {d : A.obj h ≅ B.obj h}
  {c' : A.obj g' ≅ B.obj g'} {d' : A.obj h' ≅ B.obj h'}

/-- Composition with corresponding isomorphisms keeps the correspondence. -/
theorem SameEnds.conj_iff {i : g' ≅ g} {j : h ≅ h'} (hi : SameEnds A B c' c i.hom)
    (hj : SameEnds A B d d' j.hom) (γ : g ⟶ h) :
    SameEnds A B c' d' (i.hom ≫ γ ≫ j.hom) ↔ SameEnds A B c d γ := by
  unfold SameEnds at hi hj ⊢
  simp only [Functor.map_comp, Category.assoc, hj]
  rw [← reassoc_of% hi]
  simp only [← Category.assoc, cancel_mono]
  simp only [Category.assoc, cancel_epi]

/-- The inverse of a corresponding isomorphism corresponds. -/
theorem SameEnds.inv {i : g ≅ h} (hi : SameEnds A B c d i.hom) : SameEnds A B d c i.inv := by
  unfold SameEnds at hi ⊢
  rw [← cancel_epi (A.map i.hom), reassoc_of% hi, ← A.map_comp_assoc]
  simp [← B.map_comp]

end Ends

section Transpose

variable {L : Type u₁} [Bicategory.{w₁, v₁} L] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : Pseudofunctor L D) {a b : L} {a₀ b₀ : D} (ha : F.obj a = a₀) (hb : F.obj b = b₀)
  {d : a ⟶ b} {e h : b ⟶ a} (adj : Bicategory.Adjunction d e)

/-- The named image of a transpose of a cell out of an identity. -/
theorem homImage_map_idHomCompEquiv (θ : 𝟙 a ⟶ d ≫ h) :
    (homImage F hb ha).map (idHomCompEquiv adj h θ) =
      idHomCompEquiv (homImageAdjunction F ha hb adj) _
        ((homImageId F ha).inv ≫ (homImage F ha ha).map θ ≫
          (homImageComp F ha hb ha d h).hom) := by
  obtain ⟨γ, rfl⟩ := (idHomCompEquiv adj h).symm.surjective θ
  rw [Equiv.apply_symm_apply]
  refine (Equiv.symm_apply_eq _).1 ?_
  rw [idHomCompEquiv_symm_eq, idHomCompEquiv_symm_eq]
  subst ha hb
  show (F.mapAdjunction adj).unit ≫ F.map d ◁ F.map₂ γ =
    (F.mapId a).inv ≫ F.map₂ (adj.unit ≫ d ◁ γ) ≫ (F.mapComp d h).hom
  simp [F.map₂_whisker_left]

/-- The named image of a transpose of a cell into an identity. -/
theorem homImage_map_compHomIdEquiv (θ : h ≫ d ⟶ 𝟙 b) :
    (homImage F hb ha).map (compHomIdEquiv adj h θ) =
      compHomIdEquiv (homImageAdjunction F ha hb adj) _
        ((homImageComp F hb ha hb h d).inv ≫ (homImage F hb hb).map θ ≫
          (homImageId F hb).hom) := by
  obtain ⟨γ, rfl⟩ := (compHomIdEquiv adj h).symm.surjective θ
  rw [Equiv.apply_symm_apply]
  refine (Equiv.symm_apply_eq _).1 ?_
  rw [compHomIdEquiv_symm_eq, compHomIdEquiv_symm_eq]
  subst ha hb
  show F.map₂ γ ▷ F.map d ≫ (F.mapAdjunction adj).counit =
    (F.mapComp h d).inv ≫ F.map₂ (γ ▷ d ≫ adj.counit) ≫ (F.mapId b).hom
  simp [F.map₂_whisker_right]

/-- An adjunction between named images gives one, when the pseudofunctor is an equivalence on
1-morphisms. -/
theorem nonempty_adjunction_of_homImage [(homImage F ha ha).Full] [(homImage F hb hb).Full]
    [(homImage F ha hb).Faithful] [(homImage F hb ha).Faithful]
    (adj₀ : Bicategory.Adjunction ((homImage F ha hb).obj d) ((homImage F hb ha).obj e)) :
    Nonempty (Bicategory.Adjunction d e) := by
  subst ha hb
  have : (F.mapFunctor a a).Full := inferInstanceAs (homImage F rfl rfl).Full
  have : (F.mapFunctor b b).Full := inferInstanceAs (homImage F rfl rfl).Full
  have : (F.mapFunctor a b).Faithful := inferInstanceAs (homImage F rfl rfl).Faithful
  have : (F.mapFunctor b a).Faithful := inferInstanceAs (homImage F rfl rfl).Faithful
  exact ⟨(CobordismGeneral.Values.exists_adjunction_of_map F adj₀).choose⟩

end Transpose

section Families

variable {K : Type u₀} [Bicategory.{w₀, v₀} K] {L : Type u₁} [Bicategory.{w₁, v₁} L]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] (R : Pseudofunctor K L) (F : Fin 2 → Pseudofunctor L D)
  {r : K → L} {x : K → D} (hR : ∀ a, R.obj a = r a) (hx : ∀ i a, (F i).obj (r a) = x a)

/-- The path of a family. -/
abbrev pathOf (a b : K) : (a ⟶ b) ⥤ (r a ⟶ r b) := homImage R (hR a) (hR b)

/-- The end of a path between families. -/
abbrev endOf' (i : Fin 2) (a b : K) : (r a ⟶ r b) ⥤ (x a ⟶ x b) :=
  homImage (F i) (hx i a) (hx i b)

/-- Families are read in the same way at the two ends of paths, also their cells, identities and
composites, and their cells are exactly the cells of paths with equal ends. -/
structure IsEndsEqualizer : Prop where
  /-- The ends of a family agree. -/
  obj {a b : K} (f : a ⟶ b) : (endOf' F hx 0 a b).obj ((pathOf R hR a b).obj f) =
    (endOf' F hx 1 a b).obj ((pathOf R hR a b).obj f)
  /-- The ends of a cell of families agree. -/
  cell {a b : K} {f g : a ⟶ b} (α : f ⟶ g) :
    SameEnds (endOf' F hx 0 a b) (endOf' F hx 1 a b) (eqToIso (obj f)) (eqToIso (obj g))
      ((pathOf R hR a b).map α)
  /-- The ends of the comparison of identities agree. -/
  id (a : K) : SameEnds (endOf' F hx 0 a a) (endOf' F hx 1 a a) (eqToIso (obj (𝟙 a)))
    (homImageId (F 0) (hx 0 a) ≪≫ (homImageId (F 1) (hx 1 a)).symm) (homImageId R (hR a)).hom
  /-- The ends of the comparisons of composites agree. -/
  comp {a b c : K} (f : a ⟶ b) (g : b ⟶ c) :
    SameEnds (endOf' F hx 0 a c) (endOf' F hx 1 a c) (eqToIso (obj (f ≫ g)))
      (homImageComp (F 0) (hx 0 a) (hx 0 b) (hx 0 c) _ _ ≪≫
        whiskerRightIso (eqToIso (obj f)) _ ≪≫ whiskerLeftIso _ (eqToIso (obj g)) ≪≫
          (homImageComp (F 1) (hx 1 a) (hx 1 b) (hx 1 c) _ _).symm)
      (homImageComp R (hR a) (hR b) (hR c) f g).hom
  /-- Cells of paths with equal ends come from families. -/
  lift {a b : K} {f g : a ⟶ b} (γ : (pathOf R hR a b).obj f ⟶ (pathOf R hR a b).obj g)
    (h : SameEnds (endOf' F hx 0 a b) (endOf' F hx 1 a b) (eqToIso (obj f)) (eqToIso (obj g)) γ) :
    ∃ α : f ⟶ g, (pathOf R hR a b).map α = γ
  /-- Cells of families are detected by their paths. -/
  faithful (a b : K) : (pathOf R hR a b).Faithful

variable {R F hR hx} (E : IsEndsEqualizer R F hR hx)
  (hsym : ∀ a b, TwistedSymm (endOf' F hx 0 a b) (endOf' F hx 1 a b))

include E

/-- **Cells of families** are the cells of paths with equal ends, read between isomorphic ones. -/
theorem nontrivial_iff_sameEnds {a b : K} {f g : a ⟶ b} {P Q : r a ⟶ r b}
    {c : (endOf' F hx 0 a b).obj P ≅ (endOf' F hx 1 a b).obj P}
    {d : (endOf' F hx 0 a b).obj Q ≅ (endOf' F hx 1 a b).obj Q}
    {i : (pathOf R hR a b).obj f ≅ P} {j : (pathOf R hR a b).obj g ≅ Q}
    (hi : SameEnds _ _ (eqToIso (E.obj f)) c i.hom)
    (hj : SameEnds _ _ (eqToIso (E.obj g)) d j.hom) :
    Nontrivial (f ⟶ g) ↔ ∃ γ γ' : P ⟶ Q, γ ≠ γ' ∧ SameEnds (endOf' F hx 0 a b) _ c d γ ∧
      SameEnds _ _ c d γ' := by
  have := E.faithful a b
  refine Iff.trans ⟨fun ⟨α, α', hne⟩ => ⟨_, _, fun e => hne ((pathOf R hR a b).map_injective e),
    E.cell α, E.cell α'⟩, ?_⟩ (exists_pair_congr (i.homCongr j) fun γ => ?_)
  · rintro ⟨γ, γ', hne, h, h'⟩
    obtain ⟨α, rfl⟩ := E.lift γ h
    obtain ⟨α', rfl⟩ := E.lift γ' h'
    exact nontrivial_of_ne α α' fun e => hne (congrArg _ e)
  · exact (SameEnds.conj_iff (i := i.symm) hi.inv hj γ).symm

include hsym in
/-- **The symmetry.** Two different cells of families go both ways. -/
theorem nontrivial_twisted_symm {a b : K} (f g : a ⟶ b) :
    Nontrivial (f ⟶ g) ↔ Nontrivial (g ⟶ f) := by
  have one : ∀ h : a ⟶ b, SameEnds _ _ (eqToIso (E.obj h)) (eqToIso (E.obj h))
      (Iso.refl ((pathOf R hR a b).obj h)).hom := fun h => by simp [SameEnds]
  rw [nontrivial_iff_sameEnds E (one f) (one g), nontrivial_iff_sameEnds E (one g) (one f)]
  exact ⟨hsym a b _ _, hsym a b _ _⟩

include hsym in
/-- **Cyclic permutation.** Two different cells from a composite to the identity are kept by
cyclic permutation as soon as the value of the first factor has a right adjoint. -/
theorem nontrivial_twisted_cyclic [∀ a b, (endOf' F hx 0 a b).IsEquivalence] {a b : K}
    (d : a ⟶ b) (q : b ⟶ a) {e₀ : x b ⟶ x a}
    (adj₀ : Bicategory.Adjunction ((endOf' F hx 0 a b).obj ((pathOf R hR a b).obj d)) e₀) :
    Nontrivial (d ≫ q ⟶ 𝟙 a) ↔ Nontrivial (q ≫ d ⟶ 𝟙 b) := by
  obtain ⟨eI, ⟨je⟩⟩ : ∃ eI, Nonempty ((endOf' F hx 0 b a).obj eI ≅ e₀) :=
    ⟨_, ⟨(endOf' F hx 0 b a).objObjPreimageIso e₀⟩⟩
  obtain ⟨adj⟩ : Nonempty (Bicategory.Adjunction ((pathOf R hR a b).obj d) eI) :=
    nonempty_adjunction_of_homImage (F 0) (hx 0 a) (hx 0 b)
      (FusionFieldTheory.exists_adjunction_of_iso adj₀ (Iso.refl _) je.symm).choose
  obtain ⟨c', hc'⟩ := exists_mate_transpose (homImageAdjunction (F 0) (hx 0 a) (hx 0 b) adj)
    (homImageAdjunction (F 1) (hx 1 a) (hx 1 b) adj) (eqToIso (E.obj d))
  obtain ⟨hin, hout⟩ := hc' (eqToIso (E.obj q))
  have fwd : Nontrivial (𝟙 a ⟶ d ≫ q) ↔ ∃ γ γ', γ ≠ γ' ∧
      SameEnds (endOf' F hx 0 b a) _ c' (eqToIso (E.obj q)) γ ∧
      SameEnds (endOf' F hx 0 b a) _ c' (eqToIso (E.obj q)) γ' :=
    (nontrivial_iff_sameEnds E (E.id a) (E.comp d q)).trans
      (exists_pair_congr (idHomCompEquiv adj _) fun θ => by
        unfold SameEnds
        rw [homImage_map_idHomCompEquiv, homImage_map_idHomCompEquiv, ← hin,
          ← cancel_epi (homImageId (F 0) (hx 0 a)).hom,
          ← cancel_mono (homImageComp (F 1) (hx 1 a) (hx 1 b) (hx 1 a) _ _).inv]
        simp)
  have bwd : Nontrivial (q ≫ d ⟶ 𝟙 b) ↔ ∃ γ γ', γ ≠ γ' ∧
      SameEnds (endOf' F hx 0 b a) _ (eqToIso (E.obj q)) c' γ ∧
      SameEnds (endOf' F hx 0 b a) _ (eqToIso (E.obj q)) c' γ' :=
    (nontrivial_iff_sameEnds E (E.comp q d) (E.id b)).trans
      (exists_pair_congr (compHomIdEquiv adj _) fun θ => by
        unfold SameEnds
        rw [homImage_map_compHomIdEquiv, homImage_map_compHomIdEquiv, ← hout,
          ← cancel_epi (homImageComp (F 0) (hx 0 b) (hx 0 a) (hx 0 b) _ _).inv,
          ← cancel_mono (homImageId (F 1) (hx 1 b)).hom]
        simp [eq_comm])
  rw [nontrivial_twisted_symm E hsym, fwd, bwd]
  exact ⟨hsym b a _ _, hsym b a _ _⟩

/-- **A fixed cell.** When at the ends exactly one morphism between any two is fixed by the
automorphisms of its ends, some cell between any two families is fixed by those of its ends. -/
theorem exists_twisted_fixed [∀ i a b, (endOf' F hx i a b).IsEquivalence]
    (hfix : ∀ (a b : K) (P Q : x a ⟶ x b), ∃! z : P ⟶ Q, ∀ (i : P ≅ P) (j : Q ≅ Q),
      i.hom ≫ z ≫ j.hom = z) {a b : K} (f g : a ⟶ b) :
    ∃ z : f ⟶ g, ∀ (i : f ≅ f) (j : g ≅ g), i.hom ≫ z ≫ j.hom = z := by
  have := E.faithful a b
  let P := pathOf R hR a b
  let G := fun i => endOf' F hx i a b
  obtain ⟨z, hz, -⟩ := hfix a b ((G 0).obj (P.obj f)) ((G 0).obj (P.obj g))
  let γ := (G 0).preimage z
  have hγ : ∀ (i : P.obj f ≅ P.obj f) (j : P.obj g ≅ P.obj g), i.hom ≫ γ ≫ j.hom = γ :=
    fun i j => (G 0).map_injective (by
      simp only [Functor.map_comp, γ, Functor.map_preimage]
      exact hz ((G 0).mapIso i) ((G 0).mapIso j))
  have h : SameEnds _ _ (eqToIso (E.obj f)) (eqToIso (E.obj g)) γ := by
    show (G 0).map γ ≫ (eqToIso (E.obj g)).hom = (eqToIso (E.obj f)).hom ≫ (G 1).map γ
    refine (Iso.inv_comp_eq _).1 ((hfix a b _ _).unique ?_ ?_)
    · intro i j
      have := hz (eqToIso (E.obj f) ≪≫ i ≪≫ (eqToIso (E.obj f)).symm)
        (eqToIso (E.obj g) ≪≫ j ≪≫ (eqToIso (E.obj g)).symm)
      simp only [γ, Functor.map_preimage]
      simpa using congrArg (fun t => eqToHom (E.obj f).symm ≫ t ≫ eqToHom (E.obj g)) this
    · intro i j
      obtain ⟨i', rfl⟩ := (Functor.FullyFaithful.ofFullyFaithful (G 1)).isoEquiv.surjective i
      obtain ⟨j', rfl⟩ := (Functor.FullyFaithful.ofFullyFaithful (G 1)).isoEquiv.surjective j
      simp only [Functor.FullyFaithful.isoEquiv_apply, Functor.mapIso_hom]
      rw [← Functor.map_comp_assoc, ← Functor.map_comp, Category.assoc, hγ]
  obtain ⟨α, hα⟩ := E.lift γ h
  refine ⟨α, fun i j => P.map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_comp, hα]
  exact hγ (P.mapIso i) (P.mapIso j)

end Families

end FusionFieldTheory.Boundary
