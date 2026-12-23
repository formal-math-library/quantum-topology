import Canon.ClassicalLanglands.DModule.TopForm

/-!
# Vector fields from derivations on affine opens

A family of derivations of the functions on the affine opens inside an open `U`, compatible with
restriction, is the family of values of exactly one vector field on `U`. This is how an invariant
derivation of a group scheme, known chart by chart, gives a global vector field.

## Main results

* `ClassicalLanglands.vectorFields_ext_affine`: vector fields agree when they agree on affines.
* `ClassicalLanglands.exists_vectorField_of_affine`: the gluing.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- Functions agree when they agree on the affine opens inside their domain. -/
theorem eq_of_forall_affine {V : X.left.Opens} {s t : Γ(X.left, V)}
    (h : ∀ (W : X.left.Opens) (hWV : W ≤ V), IsAffineOpen W →
      restrictSections X hWV s = restrictSections X hWV t) : s = t := by
  have hcov : ∀ x : V, ∃ W : X.left.Opens, W ≤ V ∧ x.1 ∈ W ∧ IsAffineOpen W := fun x => by
    obtain ⟨W, hW, hxW, hWV⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens x.2
    exact ⟨W, hWV, hxW, hW⟩
  choose W hWV hxW hW using hcov
  exact X.left.sheaf.eq_of_locally_eq' W V (fun x => homOfLE (hWV x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) s t fun x => h _ (hWV x) (hW x)

/-- Vector fields agreeing on affine opens are equal. -/
theorem vectorFields_ext_affine {U : X.left.Opens} {P Q : vectorFields X U}
    (h : ∀ (W : X.left.Opens) (hW : W ≤ U), IsAffineOpen W → ∀ s,
      P.1.1 ⟨W, hW⟩ s = Q.1.1 ⟨W, hW⟩ s) : P = Q := by
  refine Subtype.ext (Subtype.ext (funext fun V => LinearMap.ext fun s =>
    eq_of_forall_affine fun W hWV hW => ?_))
  rw [P.1.2.1 V ⟨W, hWV.trans V.2⟩ hWV, Q.1.2.1 V ⟨W, hWV.trans V.2⟩ hWV]
  exact h W _ hW _

/-- Derivations on the affine opens inside `U` compatible with restriction come from a unique
vector field on `U`. -/
theorem exists_vectorField_of_affine (U : X.left.Opens)
    (d : ∀ W : X.left.Opens, IsAffineOpen W → W ≤ U → Derivation k Γ(X.left, W) Γ(X.left, W))
    (hd : ∀ (W W' : X.left.Opens) (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (hWU : W ≤ U)
      (h : W' ≤ W) (s : Γ(X.left, W)),
      restrictSections X h (d W hW hWU s) = d W' hW' (h.trans hWU) (restrictSections X h s)) :
    ∃ P : vectorFields X U, ∀ (W : X.left.Opens) (hW : IsAffineOpen W) (hWU : W ≤ U)
      (s : Γ(X.left, W)), P.1.1 ⟨W, hWU⟩ s = d W hW hWU s := by
  have hglue : ∀ (V : {V : X.left.Opens // V ≤ U}) (s : Γ(X.left, V.1)),
      ∃! t : Γ(X.left, V.1), ∀ W : {W : X.left.Opens // IsAffineOpen W ∧ W ≤ V.1},
        restrictSections X W.2.2 t =
          d W.1 W.2.1 (W.2.2.trans V.2) (restrictSections X W.2.2 s) := by
    intro V s
    refine X.left.sheaf.existsUnique_gluing'
      (fun W : {W : X.left.Opens // IsAffineOpen W ∧ W ≤ V.1} => W.1) V.1
      (fun W => homOfLE W.2.2) (fun x hx => ?_) _ fun W W' => ?_
    · obtain ⟨W, hW, hxW, hWV⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hx
      exact Opens.mem_iSup.2 ⟨⟨W, hW, hWV⟩, hxW⟩
    · change restrictSections X (inf_le_left : W.1 ⊓ W'.1 ≤ W.1) _ =
        restrictSections X (inf_le_right : W.1 ⊓ W'.1 ≤ W'.1) _
      refine eq_of_forall_affine fun W'' h'' hW'' => ?_
      rw [restrictSections_restrictSections, restrictSections_restrictSections,
        hd W.1 W'' _ hW'' _ (h''.trans inf_le_left), hd W'.1 W'' _ hW'' _ (h''.trans inf_le_right),
        restrictSections_restrictSections, restrictSections_restrictSections]
  choose g hg hguniq using hglue
  let P : SectionwiseEnd X U := fun V =>
    { toFun := g V
      map_add' := fun s t => (hguniq V (s + t) _ fun W => by simp [hg V s W, hg V t W]).symm
      map_smul' := fun c s => (hguniq V (c • s) _ fun W => by simp [hg V s W]).symm }
  have hP : ∀ (V : {V : X.left.Opens // V ≤ U}) (W : X.left.Opens) (hW : IsAffineOpen W)
      (h : W ≤ V.1) (s : Γ(X.left, V.1)), restrictSections X h (P V s) =
        d W hW (h.trans V.2) (restrictSections X h s) := fun V W hW h s => hg V s ⟨W, hW, h⟩
  have hleib : ∀ (V : {V : X.left.Opens // V ≤ U}) (a b : Γ(X.left, V.1)),
      P V (a * b) = a * P V b + b * P V a := fun V a b => eq_of_forall_affine fun W h hW => by
    simp only [hP V W hW h, map_mul, map_add, Derivation.leibniz, smul_eq_mul]
  have hres : ∀ (V V' : {V : X.left.Opens // V ≤ U}) (h : V'.1 ≤ V.1) (s : Γ(X.left, V.1)),
      restrictSections X h (P V s) = P V' (restrictSections X h s) := fun V V' h s =>
    eq_of_forall_affine fun W hWV hW => by
      rw [hP V' W hW hWV, restrictSections_restrictSections, restrictSections_restrictSections,
        hP V W hW (hWV.trans h)]
  refine ⟨⟨⟨P, hres, fun x _ => ⟨⊤, trivial, 1, fun V _ a b m => ?_⟩⟩, hleib⟩,
    fun W hW hWU s => ?_⟩
  · simp only [scalarCommutator_apply, smul_eq_mul, hleib]
    ring
  · have h := hP ⟨W, hWU⟩ W hW le_rfl s
    rwa [restrictSections_self, restrictSections_self] at h

end ClassicalLanglands
