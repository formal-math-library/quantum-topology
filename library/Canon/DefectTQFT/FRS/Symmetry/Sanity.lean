/-
Tests for isomorphisms of world sheets and their lifts.
-/
import Canon.DefectTQFT.FRS.Symmetry
import Canon.DefectTQFT.FRS.Witnesses.Disc
import Canon.Lemmas.DefectTQFT.FRS.FlatSheets
import Canon.Lemmas.DefectTQFT.FRS.RoundSheets
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests for isomorphisms of world sheets and lifts

Isomorphisms contain the identity and are closed under composition and inversion.  Of the vector of
a germ only the direction matters.  The half turn exchanges the two insertions of the round sphere
and lifts to the double; the reflection that fixes both, with their germs, is no isomorphism, and
neither is the identity between sheets that differ by the sign of a germ, an object, a field or a
module.  Lifts compose, keep the sheet above above, so are unique; exchanging the two sheets of a
double commutes with the projection and is no lift.
-/

noncomputable section

universe w v u

namespace DefectTQFT.FRS.SymmetrySanity

open CategoryTheory MonoidalCategory MonObj BordismB RoundSphere DiscWitness
open scoped ContDiff Manifold Topology

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y Z : WorldSheet k A}

theorem coord_mfderiv_of_eq (F : X.carrier → Y.carrier) {x x' : X.carrier} (h : x = x')
    {v : TangentSpace (𝓡∂ 2) x} {v' : TangentSpace (𝓡∂ 2) x'} {c : ℝ}
    (hv : tangentCoord v = c • tangentCoord v') :
    tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) F x v) =
      c • tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) F x' v') := by
  subst h
  have h1 : v = c • v' := hv
  rw [h1, map_smul]
  rfl

theorem coord_comp (f : WorldSheet.Iso X Y) (g : WorldSheet.Iso Y Z) {x : X.carrier}
    {y : Y.carrier} (h : f.toDiffeomorph x = y) {v : TangentSpace (𝓡∂ 2) x}
    {w : TangentSpace (𝓡∂ 2) y} {c : ℝ}
    (hv : tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph x v) = c • tangentCoord w) :
    tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f.toDiffeomorph.trans g.toDiffeomorph) x v) =
      c • tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) g.toDiffeomorph y w) := by
  rw [Diffeomorph.coe_trans, mfderiv_comp_apply x (g.toDiffeomorph.mdifferentiable (by simp) _)
    (f.toDiffeomorph.mdifferentiable (by simp) _)]
  exact coord_mfderiv_of_eq g.toDiffeomorph h hv

theorem coord_mfderiv_id (x : X.carrier) (v : TangentSpace (𝓡∂ 2) x) :
    tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) (_root_.id : X.carrier → X.carrier) x v) =
      tangentCoord v :=
  congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) mfderiv_id

theorem false_of_preservesAt {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡∂ 2) X.carrier}
    {f : S → X.carrier} {s : S} (h : oS.PreservesAt o f s) (h' : oS.PreservesAt (-o) f s) :
    False := by
  obtain ⟨L, hL, ho⟩ := h
  obtain ⟨L', hL', ho'⟩ := h'
  obtain rfl : L = L' := LinearEquiv.ext fun v => (hL v).trans (hL' v).symm
  exact Module.Ray.ne_neg_self _ (ho.symm.trans ho')

/-- The identity is an isomorphism. -/
def idIso (X : WorldSheet k A) : WorldSheet.Iso X X where
  toDiffeomorph := Diffeomorph.refl (𝓡∂ 2) X.carrier ∞
  preserves := Manifold.Orientation.preserves_diffeomorph_refl _
  bulkEquiv := Equiv.refl _
  map_bulkPt _ := rfl
  map_bulkVec _ := ⟨1, one_pos, (coord_mfderiv_id _ _).trans (one_smul ℝ _).symm⟩
  bulkLeft_eq _ := rfl
  bulkRight_eq _ := rfl
  bulkField_eq _ := rfl
  bdryEquiv := Equiv.refl _
  map_bdryPt _ := rfl
  map_bdryVec _ := ⟨1, one_pos, (coord_mfderiv_id _ _).trans (one_smul ℝ _).symm⟩
  bdryColour_eq _ := rfl
  bdrySource_eq _ := rfl
  bdryTarget_eq _ := rfl
  bdryField_eq _ := rfl
  segmentLabel_eq _ _ h := congrArg X.segmentLabel (Subtype.ext h).symm

/-- Isomorphisms compose. -/
def compIso (f : WorldSheet.Iso X Y) (g : WorldSheet.Iso Y Z) : WorldSheet.Iso X Z where
  toDiffeomorph := f.toDiffeomorph.trans g.toDiffeomorph
  preserves := f.preserves.diffeomorph_trans g.preserves
  bulkEquiv := f.bulkEquiv.trans g.bulkEquiv
  map_bulkPt b := (congrArg g.toDiffeomorph (f.map_bulkPt b)).trans (g.map_bulkPt _)
  map_bulkVec b := by
    obtain ⟨c, hc, h⟩ := f.map_bulkVec b
    obtain ⟨d, hd, h'⟩ := g.map_bulkVec (f.bulkEquiv b)
    exact ⟨c * d, mul_pos hc hd, by rw [coord_comp f g (f.map_bulkPt b) h, h', smul_smul]; rfl⟩
  bulkLeft_eq b := (g.bulkLeft_eq _).trans (f.bulkLeft_eq b)
  bulkRight_eq b := (g.bulkRight_eq _).trans (f.bulkRight_eq b)
  bulkField_eq b := (g.bulkField_eq _).trans (f.bulkField_eq b)
  bdryEquiv := f.bdryEquiv.trans g.bdryEquiv
  map_bdryPt b := (congrArg g.toDiffeomorph (f.map_bdryPt b)).trans (g.map_bdryPt _)
  map_bdryVec b := by
    obtain ⟨c, hc, h⟩ := f.map_bdryVec b
    obtain ⟨d, hd, h'⟩ := g.map_bdryVec (f.bdryEquiv b)
    exact ⟨c * d, mul_pos hc hd, by rw [coord_comp f g (f.map_bdryPt b) h, h', smul_smul]; rfl⟩
  bdryColour_eq b := (g.bdryColour_eq _).trans (f.bdryColour_eq b)
  bdrySource_eq b := (g.bdrySource_eq _).trans (f.bdrySource_eq b)
  bdryTarget_eq b := (g.bdryTarget_eq _).trans (f.bdryTarget_eq b)
  bdryField_eq b := (g.bdryField_eq _).trans (f.bdryField_eq b)
  segmentLabel_eq x z h := by
    have hy : f.toDiffeomorph x.1 ∈ (𝓡∂ 2).boundary Y.carrier \ Set.range Y.bdryPt := by
      refine ⟨(f.toDiffeomorph.image_boundary (by simp)).subset ⟨x.1, x.2.1, rfl⟩, ?_⟩
      rintro ⟨b, hb⟩
      refine x.2.2 ⟨f.bdryEquiv.symm b, f.toDiffeomorph.injective ?_⟩
      change f.toDiffeomorph _ = f.toDiffeomorph _
      rw [f.map_bdryPt, Equiv.apply_symm_apply, hb]
    exact (g.segmentLabel_eq ⟨_, hy⟩ z h).trans (f.segmentLabel_eq x ⟨_, hy⟩ rfl)

theorem coord_symm (f : WorldSheet.Iso X Y) {x : X.carrier} {y : Y.carrier}
    (h : f.toDiffeomorph x = y) {v : TangentSpace (𝓡∂ 2) x} {w : TangentSpace (𝓡∂ 2) y} {c : ℝ}
    (hc : 0 < c)
    (hv : tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph x v) = c • tangentCoord w) :
    tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph.symm y w) = c⁻¹ • tangentCoord v := by
  have h1 := coord_mfderiv_of_eq f.toDiffeomorph.symm h hv
  have h2 : mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph.symm (f.toDiffeomorph x)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph x v) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (f.toDiffeomorph.symm ∘ f.toDiffeomorph) x v :=
    (mfderiv_comp_apply x (f.toDiffeomorph.symm.mdifferentiable (by simp) _)
      (f.toDiffeomorph.mdifferentiable (by simp) _) v).symm
  have h3 : (f.toDiffeomorph.symm ∘ f.toDiffeomorph : X.carrier → X.carrier) = _root_.id :=
    funext f.toDiffeomorph.symm_apply_apply
  rw [h2, h3, mfderiv_id] at h1
  refine (eq_inv_smul_iff₀ hc.ne').2 ?_
  exact h1.symm

/-- An isomorphism has an inverse. -/
theorem exists_inverse (f : WorldSheet.Iso X Y) :
    ∃ g : WorldSheet.Iso Y X, ∀ x, g.toDiffeomorph (f.toDiffeomorph x) = x := by
  have hb : ∀ b, f.toDiffeomorph.symm (Y.bulkPt b) = X.bulkPt (f.bulkEquiv.symm b) := fun b =>
    f.toDiffeomorph.injective (by
      change f.toDiffeomorph _ = f.toDiffeomorph _
      rw [Diffeomorph.apply_symm_apply, f.map_bulkPt, Equiv.apply_symm_apply])
  have hd : ∀ b, f.toDiffeomorph.symm (Y.bdryPt b) = X.bdryPt (f.bdryEquiv.symm b) := fun b =>
    f.toDiffeomorph.injective (by
      change f.toDiffeomorph _ = f.toDiffeomorph _
      rw [Diffeomorph.apply_symm_apply, f.map_bdryPt, Equiv.apply_symm_apply])
  refine ⟨{
    toDiffeomorph := f.toDiffeomorph.symm
    preserves := f.preserves.diffeomorph_symm
    bulkEquiv := f.bulkEquiv.symm
    map_bulkPt := hb
    map_bulkVec := fun b => ?_
    bulkLeft_eq := fun b => by simpa using (f.bulkLeft_eq (f.bulkEquiv.symm b)).symm
    bulkRight_eq := fun b => by simpa using (f.bulkRight_eq (f.bulkEquiv.symm b)).symm
    bulkField_eq := fun b => ?_
    bdryEquiv := f.bdryEquiv.symm
    map_bdryPt := hd
    map_bdryVec := fun b => ?_
    bdryColour_eq := fun b => by simpa using (f.bdryColour_eq (f.bdryEquiv.symm b)).symm
    bdrySource_eq := fun b => by simpa using (f.bdrySource_eq (f.bdryEquiv.symm b)).symm
    bdryTarget_eq := fun b => by simpa using (f.bdryTarget_eq (f.bdryEquiv.symm b)).symm
    bdryField_eq := fun b => ?_
    segmentLabel_eq := fun y x h => (f.segmentLabel_eq x y (by rw [← h]; simp)).symm },
    fun x => f.toDiffeomorph.symm_apply_apply x⟩
  · obtain ⟨b, rfl⟩ := f.bulkEquiv.surjective b
    obtain ⟨c, hc, h⟩ := f.map_bulkVec b
    rw [Equiv.symm_apply_apply]
    exact ⟨c⁻¹, inv_pos.2 hc, coord_symm f (f.map_bulkPt b) hc h⟩
  · obtain ⟨b, rfl⟩ := f.bulkEquiv.surjective b
    rw [Equiv.symm_apply_apply]
    exact (f.bulkField_eq b).symm
  · obtain ⟨b, rfl⟩ := f.bdryEquiv.surjective b
    obtain ⟨c, hc, h⟩ := f.map_bdryVec b
    rw [Equiv.symm_apply_apply]
    exact ⟨c⁻¹, inv_pos.2 hc, coord_symm f (f.map_bdryPt b) hc h⟩
  · obtain ⟨b, rfl⟩ := f.bdryEquiv.surjective b
    rw [Equiv.symm_apply_apply]
    exact (f.bdryField_eq b).symm

/-- An isomorphism over the identity fixes every insertion. -/
theorem bulkEquiv_of_identity (f : WorldSheet.Iso X X) (hf : ∀ x, f.toDiffeomorph x = x)
    (b : X.Bulk) : f.bulkEquiv b = b :=
  (X.bulkPt_injective ((hf _).symm.trans (f.map_bulkPt b))).symm

/-- The sheet `X` with all germs reversed. -/
def reverseGerms (X : WorldSheet k A) : WorldSheet k A :=
  { X with
    bulkVec := fun b => -X.bulkVec b
    bulkVec_ne_zero := fun b => neg_ne_zero.2 (X.bulkVec_ne_zero b)
    bdryVec := fun b => -X.bdryVec b
    bdryVec_ne_zero := fun b => neg_ne_zero.2 (X.bdryVec_ne_zero b)
    bdryVec_tangent := fun b => by
      change (-tangentCoord (X.bdryVec b)) 0 = 0
      simp [X.bdryVec_tangent b] }

theorem eq_zero_of_germ {x x' : X.carrier} {v : TangentSpace (𝓡∂ 2) x}
    {v' : TangentSpace (𝓡∂ 2) x'} (hvv : tangentCoord v = tangentCoord v') {c : ℝ} (hc : 0 < c)
    (hv : tangentCoord v = c • tangentCoord (-v')) : v' = 0 := by
  have h1 : tangentCoord v' = c • -tangentCoord v' := hvv.symm.trans hv
  have h2 : (1 + c) • tangentCoord v' = 0 := by
    rw [add_smul, one_smul]
    conv_lhs => arg 1; rw [h1]
    simp
  exact (smul_eq_zero.1 h2).resolve_left (by positivity)

/-- The identity does not map a sheet with an insertion to the one with the germs reversed. -/
theorem germ_not_reversed (h : Nonempty X.Bulk ∨ Nonempty X.Bdry)
    (f : WorldSheet.Iso X (reverseGerms X)) :
    ¬ ∀ x : X.carrier, f.toDiffeomorph x = x := by
  intro hf
  have hid : (⇑f.toDiffeomorph : X.carrier → X.carrier) = _root_.id := funext hf
  rcases h with ⟨⟨b⟩⟩ | ⟨⟨b⟩⟩
  · obtain ⟨c, hc, h⟩ := f.map_bulkVec b
    have he : f.bulkEquiv b = b :=
      (X.bulkPt_injective ((hf (X.bulkPt b)).symm.trans (f.map_bulkPt b))).symm
    have h' : tangentCoord (X.bulkVec b) = c • tangentCoord (-X.bulkVec (f.bulkEquiv b)) := by
      rw [hid] at h
      exact ((coord_mfderiv_id _ _).symm.trans h)
    exact X.bulkVec_ne_zero _ (eq_zero_of_germ (X := X)
      (congrArg (fun b => tangentCoord (X.bulkVec b)) he.symm) hc h')
  · obtain ⟨c, hc, h⟩ := f.map_bdryVec b
    have he : f.bdryEquiv b = b :=
      (X.bdryPt_injective ((hf (X.bdryPt b)).symm.trans (f.map_bdryPt b))).symm
    have h' : tangentCoord (X.bdryVec b) = c • tangentCoord (-X.bdryVec (f.bdryEquiv b)) := by
      rw [hid] at h
      exact ((coord_mfderiv_id _ _).symm.trans h)
    exact X.bdryVec_ne_zero _ (eq_zero_of_germ (X := X)
      (congrArg (fun b => tangentCoord (X.bdryVec b)) he.symm) hc h')

/-- The sheet `X` with the vectors of all germs multiplied by a positive number. -/
def scaleGerms (X : WorldSheet k A) {c : ℝ} (hc : 0 < c) : WorldSheet k A :=
  { X with
    bulkVec := fun b => c • X.bulkVec b
    bulkVec_ne_zero := fun b => smul_ne_zero hc.ne' (X.bulkVec_ne_zero b)
    bdryVec := fun b => c • X.bdryVec b
    bdryVec_ne_zero := fun b => smul_ne_zero hc.ne' (X.bdryVec_ne_zero b)
    bdryVec_tangent := fun b => by
      change (c • tangentCoord (X.bdryVec b)) 0 = 0
      simp [X.bdryVec_tangent b] }

/-- A germ has a direction and no speed: the identity is an isomorphism to the sheet with the
vectors multiplied by a positive number. -/
theorem exists_iso_scaleGerms (X : WorldSheet k A) {c : ℝ} (hc : 0 < c) :
    ∃ f : WorldSheet.Iso X (scaleGerms X hc), ∀ x : X.carrier, f.toDiffeomorph x = x :=
  ⟨{ idIso X with
    map_bulkVec := fun b => ⟨c⁻¹, inv_pos.2 hc, (coord_mfderiv_id _ _).trans
      (inv_smul_smul₀ hc.ne' (tangentCoord (X.bulkVec b))).symm⟩
    map_bdryVec := fun b => ⟨c⁻¹, inv_pos.2 hc, (coord_mfderiv_id _ _).trans
      (inv_smul_smul₀ hc.ne' (tangentCoord (X.bdryVec b))).symm⟩ }, fun _ => rfl⟩

section Decoration

variable {l r : Bool → C}

/-- The identity of the sphere keeps the bulk fields. -/
theorem bulkField_eq_of_identity {φ φ' : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A}
    (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)) (hφ' : ∀ b, φ' b ∈ bulkFields k A (l b) (r b))
    (f : WorldSheet.Iso (RoundSheets.spherePair φ hφ) (RoundSheets.spherePair φ' hφ'))
    (hf : ∀ x, f.toDiffeomorph x = x) : φ = φ' := by
  funext b
  have he : f.bulkEquiv b = b := ((RoundSheets.spherePair φ hφ).bulkPt_injective
    ((hf _).symm.trans (f.map_bulkPt b))).symm
  have h := f.bulkField_eq b
  rw [he] at h
  exact ((Arrow.mk_inj _ _).1 h).symm

/-- The identity of the sphere keeps the objects of the bulk insertions. -/
theorem bulkObjects_eq_of_identity {l' r' : Bool → C} {φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A}
    {φ' : ∀ b, (l' b ⊗ A) ⊗ r' b ⟶ A} (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))
    (hφ' : ∀ b, φ' b ∈ bulkFields k A (l' b) (r' b))
    (f : WorldSheet.Iso (RoundSheets.spherePair φ hφ) (RoundSheets.spherePair φ' hφ'))
    (hf : ∀ x, f.toDiffeomorph x = x) : l = l' ∧ r = r' := by
  have he : ∀ b : Bool, f.bulkEquiv b = b := fun b =>
    ((RoundSheets.spherePair φ' hφ').bulkPt_injective ((hf _).symm.trans (f.map_bulkPt b))).symm
  exact ⟨funext fun b => (f.bulkLeft_eq b).symm.trans (congrArg l' (he b)),
    funext fun b => (f.bulkRight_eq b).symm.trans (congrArg r' (he b))⟩

/-- The identity of the disc keeps the objects of the boundary insertions. -/
theorem bdryObjects_eq_of_identity {m : Bool → Mod C A} {c c' : Bool → C}
    {ψ : ∀ b, (m b).X ⊗ c b ⟶ (m (!b)).X} {ψ' : ∀ b, (m b).X ⊗ c' b ⟶ (m (!b)).X}
    (hψ : ∀ b, ψ b ∈ boundaryFields k (m b) (m (!b)) (c b))
    (hψ' : ∀ b, ψ' b ∈ boundaryFields k (m b) (m (!b)) (c' b))
    (f : WorldSheet.Iso (FlatDisc.discPair m ψ hψ) (FlatDisc.discPair m ψ' hψ'))
    (hf : ∀ x, f.toDiffeomorph x = x) : c = c' := by
  have he : ∀ b : Bool, f.bdryEquiv b = b := fun b =>
    ((FlatDisc.discPair m ψ' hψ').bdryPt_injective ((hf _).symm.trans (f.map_bdryPt b))).symm
  exact funext fun b => (f.bdryColour_eq b).symm.trans (congrArg c' (he b))

/-- The identity of the disc keeps the boundary fields. -/
theorem bdryField_eq_of_identity {U V W W' : C} {φ : bulkFields k A U V} {M N : Mod C A}
    {ψ χ : boundaryFields k M N W} {ψ' χ' : boundaryFields k N M W'}
    (f : WorldSheet.Iso (DiscWitness.disc U V φ M N W W' ψ ψ')
      (DiscWitness.disc U V φ M N W W' χ χ'))
    (hf : ∀ x, f.toDiffeomorph x = x) : ψ = χ ∧ ψ' = χ' := by
  have he : ∀ b : Bool, f.bdryEquiv b = b := fun b =>
    ((DiscWitness.disc U V φ M N W W' ψ ψ').bdryPt_injective
      ((hf _).symm.trans (f.map_bdryPt b))).symm
  have h : ∀ b : Bool, _ := fun b => f.bdryField_eq b
  have h1 := h true
  have h2 := h false
  rw [he] at h1 h2
  exact ⟨Subtype.ext ((Arrow.mk_inj _ _).1 h1).symm, Subtype.ext ((Arrow.mk_inj _ _).1 h2).symm⟩

/-- Isomorphic discs carry the same module. -/
theorem module_eq {M N : Mod C A}
    (f : WorldSheet.Iso (plainDisc (k := k) M) (plainDisc (k := k) N)) : M = N := by
  have hx : diameterEnd true ∈ (𝓡∂ 2).boundary Disc \ Set.range (Empty.elim : Empty → Disc) :=
    ⟨diameterEnd_mem_boundary true, fun ⟨b, _⟩ => b.elim⟩
  exact (f.segmentLabel_eq ⟨_, hx⟩ ⟨f.toDiffeomorph (diameterEnd true),
    (f.toDiffeomorph.image_boundary (by simp)).subset ⟨_, hx.1, rfl⟩,
    fun ⟨b, _⟩ => b.elim⟩ rfl).symm

variable {φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A} (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

/-- The reflection of the sphere, which fixes both insertions and their germs, is no
isomorphism. -/
theorem reflection_not_iso
    (f : WorldSheet.Iso (RoundSheets.spherePair φ hφ) (RoundSheets.spherePair φ hφ)) :
    ¬ ∀ p, f.toDiffeomorph (RoundSheets.toSheet p) =
      RoundSheets.toSheet (RoundSheets.flip p) := by
  intro hf
  obtain ⟨p⟩ : Nonempty S2 := ⟨RoundSheets.polePt true⟩
  have h1 := Manifold.Orientation.PreservesAt.comp (f.preserves (RoundSheets.toSheet p))
    (RoundSheets.preserves_toSheet p) (f.toDiffeomorph.mdifferentiable (by simp) _)
    (RoundSheets.toSheet.mdifferentiable (by simp) _)
  have e : (⇑f.toDiffeomorph ∘ RoundSheets.toSheet) = RoundSheets.toSheet ∘ RoundSheets.flip :=
    funext hf
  rw [e] at h1
  exact false_of_preservesAt (X := RoundSheets.spherePair φ hφ) h1
    (RoundSheets.reverses_toSheet_flip p)

end Decoration

section HalfTurn

/-- The half turn of space about the second axis. -/
def spaceTurn : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  RoundSheets.spaceFlip.trans (LinearIsometryEquiv.neg ℝ)

theorem det_spaceTurn : LinearMap.det (spaceTurn.toLinearEquiv :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  have e : (spaceTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (-1 : ℝ) • (RoundSheets.spaceFlip.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    ext v
    simp [spaceTurn]
  rw [e, LinearMap.det_smul, RoundSheets.det_spaceFlip, finrank_euclideanSpace_fin]
  norm_num

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The half turn of the sphere. -/
def turn : S2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S2 where
  toEquiv := Manifold.sphereEquiv spaceTurn
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) spaceTurn).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 2) spaceTurn.symm).of_le le_top

theorem turn_ofSpace {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    turn (ofSpace p) = ofSpace (-p.1, p.2.1, -p.2.2) := by
  have hq : sqLength (-p.1, p.2.1, -p.2.2) = sqLength p := by simp [sqLength]
  refine Subtype.ext ?_
  change spaceTurn (ofSpace p).1 = _
  rw [val_ofSpace hp, val_ofSpace (hq.symm ▸ hp), hq, map_smul]
  congr 1
  simp only [spaceTurn, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_neg,
    RoundSheets.spaceFlip_toE3]
  ext i
  fin_cases i <;> simp [toE3_apply]

theorem turn_polePt (b : Bool) : turn (RoundSheets.polePt b) = RoundSheets.polePt (!b) := by
  rw [RoundSheets.polePt_eq, RoundSheets.polePt_eq, turn_ofSpace (by
    cases b <;> norm_num [sqLength, heightSign])]
  cases b <;> simp [heightSign]

theorem turn_germ (b : Bool) :
    mfderiv (𝓡 2) (𝓡 2) turn (RoundSheets.polePt b)
        (RoundSheets.poleVec b (-heightSign b, 0, 0)) =
      RoundSheets.poleVec (!b) (-heightSign (!b), 0, 0) := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
  have hL : L (shifted b (0, 0, heightSign b)) = shifted (!b) (0, 0, heightSign (!b)) := by
    cases b <;> norm_num [L, shifted, heightSign]
  have hp := RoundSheets.sqLength_polePt_pos b
  refine (RoundSheets.mfderiv_of_linear turn.contMDiff L (fun p hp' => turn_ofSpace hp') hp
    (by rw [hL]; exact RoundSheets.sqLength_polePt_pos _) _).trans ?_
  rw [hL]
  cases b <;> norm_num [L, heightSign] <;> rfl

theorem preserves_turn : (ClosedOrientedManifold.sphere 2).orientation.Preserves
    (ClosedOrientedManifold.sphere 2).orientation turn := by
  have h : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2)
      (Manifold.sphereEquiv spaceTurn) := by
    rw [Manifold.preserves_sphereEquiv_iff, det_spaceTurn]
    norm_num
  exact h

variable (U : FGModuleCat ℚ) (φ : bulkFields ℚ (𝟙_ (FGModuleCat ℚ)) U U)

/-- The half turn is an isomorphism of the sphere with two equal insertions, exchanging them. -/
theorem exists_iso_exchanging :
    ∃ f : WorldSheet.Iso (RoundSheets.spherePair (fun _ => φ.1) fun _ => φ.2)
        (RoundSheets.spherePair (fun _ => φ.1) fun _ => φ.2),
      (∀ b, f.bulkEquiv b = !b) ∧
        ∀ p, f.toDiffeomorph (RoundSheets.toSheet p) = RoundSheets.toSheet (turn p) := by
  let F := RoundSheets.toSheet.symm.trans (turn.trans RoundSheets.toSheet)
  have hF : ∀ p, F (RoundSheets.toSheet p) = RoundSheets.toSheet (turn p) := fun p => by
    simp [F]
  have hpt : ∀ b, F (RoundSheets.toSheet (RoundSheets.polePt b)) =
      RoundSheets.toSheet (RoundSheets.polePt (!b)) := fun b => by rw [hF, turn_polePt]
  refine ⟨{
    toDiffeomorph := F
    preserves := (RoundSheets.preserves_toSheet.diffeomorph_symm).diffeomorph_trans
      (preserves_turn.diffeomorph_trans RoundSheets.preserves_toSheet)
    bulkEquiv := ⟨not, not, Bool.not_not, Bool.not_not⟩
    map_bulkPt := hpt
    map_bulkVec := fun (b : Bool) => ⟨1, one_pos, ?_⟩
    bulkLeft_eq := fun _ => rfl
    bulkRight_eq := fun _ => rfl
    bulkField_eq := fun _ => rfl
    bdryEquiv := Equiv.refl _
    map_bdryPt := fun b => b.elim
    map_bdryVec := fun b => b.elim
    bdryColour_eq := fun b => b.elim
    bdrySource_eq := fun b => b.elim
    bdryTarget_eq := fun b => b.elim
    bdryField_eq := fun b => b.elim
    segmentLabel_eq := fun x => absurd x.2.1 (RoundSheets.notMem_boundary_sheet x.1) },
    fun _ => rfl, hF⟩
  · have h1 := mfderiv_comp_apply (RoundSheets.polePt b) (F.mdifferentiable (by simp) _)
      (RoundSheets.toSheet.mdifferentiable (by simp) _)
      (RoundSheets.poleVec b (-heightSign b, 0, 0))
    have e : (⇑F ∘ RoundSheets.toSheet) = RoundSheets.toSheet ∘ turn := funext hF
    rw [e, mfderiv_comp_apply (RoundSheets.polePt b)
      (RoundSheets.toSheet.mdifferentiable (by simp) _) (turn.mdifferentiable (by simp) _),
      turn_germ] at h1
    rw [one_smul]
    refine (congrArg tangentCoord h1.symm).trans ?_
    show tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) RoundSheets.toSheet (turn (RoundSheets.polePt b)) _) = _
    rw [turn_polePt]
    rfl

/-- The half turn lifts to the double: it turns the upper sphere, and the lower one through the
reflection. -/
theorem exists_lift_of_turn
    {f : WorldSheet.Iso (RoundSheets.spherePair (fun _ => φ.1) fun _ => φ.2)
      (RoundSheets.spherePair (fun _ => φ.1) fun _ => φ.2)}
    (hf : ∀ p, f.toDiffeomorph (RoundSheets.toSheet p) = RoundSheets.toSheet (turn p)) :
    ∃ g, (RoundSheets.sphereDouble (fun _ => φ.1) fun _ => φ.2).IsLift
      (RoundSheets.sphereDouble (fun _ => φ.1) fun _ => φ.2) f g := by
  let h : S2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S2 := RoundSheets.flip.trans (turn.trans RoundSheets.flip)
  have hh : (ClosedOrientedManifold.sphere 2).orientation.Preserves
      (ClosedOrientedManifold.sphere 2).orientation h := by
    refine Manifold.Orientation.Preserves.diffeomorph_trans RoundSheets.reverses_flip
      ((Manifold.Orientation.preserves_neg_neg_iff.2 preserves_turn).diffeomorph_trans ?_)
    have h1 := Manifold.Orientation.preserves_neg_neg_iff.2 RoundSheets.reverses_flip
    rwa [Manifold.Orientation.neg_neg] at h1
  have hflip : ∀ p, RoundSheets.flip (RoundSheets.flip p) = p := fun p =>
    Subtype.ext (Submodule.reflection_reflection _ _)
  refine ⟨Diffeomorph.sumCongr turn h, preserves_turn.sumMap hh, fun s => ?_⟩
  rcases s with p | p
  · exact (hf p).symm
  · exact (congrArg RoundSheets.toSheet (hflip (turn (RoundSheets.flip p)))).trans
      (hf (RoundSheets.flip p)).symm

end HalfTurn

section Lifts

variable {D : Double X} {D' : Double Y} {D'' : Double Z}

/-- The identity is a lift of the identity. -/
theorem isLift_refl (D : Double X) :
    D.IsLift D (idIso X) (Diffeomorph.refl (𝓡 2) D.surface.surface.carrier ∞) :=
  ⟨Manifold.Orientation.preserves_diffeomorph_refl _, fun s => by
    simp only [Diffeomorph.coe_refl]
    rfl⟩

/-- Lifts compose. -/
theorem isLift_comp {f : WorldSheet.Iso X Y} {g : WorldSheet.Iso Y Z}
    {F : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
    {G : D'.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D''.surface.surface.carrier}
    (hF : D.IsLift D' f F) (hG : D'.IsLift D'' g G) :
    D.IsLift D'' (compIso f g) (F.trans G) :=
  ⟨hF.1.diffeomorph_trans hG.1, fun s => (hG.2 (F s)).trans (congrArg g.toDiffeomorph (hF.2 s))⟩

theorem snd_sq (D : Double X) (s : D.surface.surface.carrier) :
    (D.incl s).2 ^ 2 = D.height (D.incl s).1 :=
  (D.range_incl ▸ Set.mem_range_self s :
    D.incl s ∈ {p : X.carrier × ℝ | p.2 ^ 2 = D.height p.1})

theorem snd_eq_zero_iff (D : Double X) (s : D.surface.surface.carrier) :
    (D.incl s).2 = 0 ↔ (D.incl s).1 ∈ (𝓡∂ 2).boundary X.carrier := by
  rw [← D.isBoundaryDefining.eq_zero_iff, ← snd_sq]
  exact (pow_eq_zero_iff two_ne_zero).symm

/-- A lift keeps the upper sheet above. -/
theorem isLift_pos {f : WorldSheet.Iso X Y}
    {g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
    (h : D.IsLift D' f g) {s : D.surface.surface.carrier} (hs : 0 < (D.incl s).2) :
    0 < (D'.incl (g s)).2 := by
  rcases lt_trichotomy (0 : ℝ) (D'.incl (g s)).2 with h' | h' | h'
  · exact h'
  · exfalso
    have hb : f.toDiffeomorph (D.incl s).1 ∈ (𝓡∂ 2).boundary Y.carrier :=
      h.2 s ▸ (snd_eq_zero_iff D' (g s)).1 h'.symm
    rw [← f.toDiffeomorph.image_boundary (by simp)] at hb
    obtain ⟨x, hx, he⟩ := hb
    rw [f.toDiffeomorph.injective he] at hx
    exact hs.ne' ((snd_eq_zero_iff D s).2 hx)
  · exfalso
    have hd : ∀ {W : WorldSheet k A} (E : Double W) (t : E.surface.surface.carrier),
        MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) t := fun E t =>
      ((contMDiff_fst.comp E.contMDiff_incl).mdifferentiable (by simp)) t
    have h1 := Manifold.Orientation.PreservesAt.comp (f := fun y => (D.incl y).1)
      (g := f.toDiffeomorph) (f.preserves (D.incl s).1)
      (D.upper_orientation s hs) (f.toDiffeomorph.mdifferentiable (by simp) _) (hd D s)
    have h2 := Manifold.Orientation.PreservesAt.comp (D'.lower_orientation (g s) h') (h.1 s)
      (hd D' (g s)) (g.mdifferentiable (by simp) _)
    have e : ((fun y => (D'.incl y).1) ∘ g) = (⇑f.toDiffeomorph ∘ fun y => (D.incl y).1) :=
      funext h.2
    rw [e] at h2
    exact false_of_preservesAt h1 h2

/-- A lift keeps the lower sheet below. -/
theorem isLift_neg {f : WorldSheet.Iso X Y}
    {g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
    (h : D.IsLift D' f g) {s : D.surface.surface.carrier} (hs : (D.incl s).2 < 0) :
    (D'.incl (g s)).2 < 0 := by
  obtain ⟨s', hs'⟩ : ((D.incl s).1, -(D.incl s).2) ∈ Set.range D.incl := by
    rw [D.range_incl]
    simpa using snd_sq D s
  have hp := isLift_pos h (s := s') (by rw [hs']; simpa using hs)
  have hsq : (D'.incl (g s)).2 ^ 2 = (D'.incl (g s')).2 ^ 2 := by
    rw [snd_sq, snd_sq, h.2, h.2, hs']
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
  · have hh : g s = g s' := D'.injective_incl (Prod.ext (by rw [h.2, h.2, hs']) e)
    have := congrArg (fun t => (D.incl t).2) (g.injective hh)
    simp only [hs'] at this
    linarith
  · linarith

/-- An isomorphism has at most one lift. -/
theorem isLift_unique {f : WorldSheet.Iso X Y}
    {g g' : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
    (h : D.IsLift D' f g) (h' : D.IsLift D' f g') (s : D.surface.surface.carrier) :
    g s = g' s := by
  have h1 : (D'.incl (g s)).1 = (D'.incl (g' s)).1 := (h.2 s).trans (h'.2 s).symm
  refine D'.injective_incl (Prod.ext h1 ?_)
  have hsq : (D'.incl (g s)).2 ^ 2 = (D'.incl (g' s)).2 ^ 2 := by rw [snd_sq, snd_sq, h1]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
  · exact e
  rcases lt_trichotomy (0 : ℝ) (D.incl s).2 with hs | hs | hs
  · linarith [isLift_pos h hs, isLift_pos h' hs]
  · have hx := (snd_eq_zero_iff D s).1 hs.symm
    have hy : (D'.incl (g s)).1 ∈ (𝓡∂ 2).boundary Y.carrier := by
      rw [h.2, ← f.toDiffeomorph.image_boundary (by simp)]
      exact ⟨_, hx, rfl⟩
    rw [(snd_eq_zero_iff D' (g s)).2 hy, (snd_eq_zero_iff D' (g' s)).2 (h1 ▸ hy)]
  · linarith [isLift_neg h hs, isLift_neg h' hs]

variable {l r : Bool → C} {φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A}
  (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

/-- Exchanging the two spheres commutes with the projection and is no lift. -/
theorem exists_exchange_not_lift :
    ∃ g : (RoundSheets.sphereDouble φ hφ).surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (RoundSheets.sphereDouble φ hφ).surface.surface.carrier,
      (∀ s, ((RoundSheets.sphereDouble φ hφ).incl (g s)).1 =
        ((RoundSheets.sphereDouble φ hφ).incl s).1) ∧
      ¬ (RoundSheets.sphereDouble φ hφ).IsLift (RoundSheets.sphereDouble φ hφ)
        (idIso (RoundSheets.spherePair φ hφ)) g := by
  let g : (S2 ⊕ S2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (S2 ⊕ S2) :=
    (Diffeomorph.sumCongr RoundSheets.flip RoundSheets.flip).trans
      (Diffeomorph.sumComm (𝓡 2) S2 ∞ S2)
  have hflip : ∀ p, RoundSheets.flip (RoundSheets.flip p) = p := fun p =>
    Subtype.ext (Submodule.reflection_reflection _ _)
  refine ⟨g, fun s => ?_, fun h => ?_⟩
  · rcases s with p | p
    · exact congrArg RoundSheets.toSheet (hflip p)
    · rfl
  · have h1 := isLift_pos h (s := Sum.inl (RoundSheets.polePt true))
      (show (0 : ℝ) < 1 from one_pos)
    have h2 : (0 : ℝ) < -1 := h1
    norm_num at h2

end Lifts

end DefectTQFT.FRS.SymmetrySanity

end
