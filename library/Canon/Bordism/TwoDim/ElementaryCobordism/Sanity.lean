/-
Tests for the elementary two-dimensional cobordisms.
-/
import Canon.Bordism.ElementaryCobordism
import Canon.Bordism.Morse
import Canon.Bordism.TwoDim.ElementaryCobordism
import Canon.Lemmas.Bordism.Circles
import Canon.Lemmas.Bordism.CutMorse
import Canon.Lemmas.Bordism.ElementaryCobordism
import Canon.Lemmas.Bordism.ElementaryCount
import Canon.Lemmas.Bordism.MorseModels
import Canon.Lemmas.Bordism.MorseModelsPants
import Canon.Lemmas.Bordism.MorseSurfaceBottom

/-!
# Tests for `Canon.Bordism.TwoDim.ElementaryCobordism`

The pieces and the cylinders: the four pieces `M₁⁰`, `M₀¹`, `M₁²`, `M₂¹` are elementary; so is
the disjoint union of an elementary cobordism with an identity on either side, for instance
the pair of pants between two cylinders.  The identity of a disjoint union is the disjoint
union of the identities, and every closed oriented one-dimensional manifold is a disjoint
union of finitely many circles, so the identities that are added are disjoint unions of
finitely many copies of the cylinder over the circle.

What is not elementary.  A two-dimensional field theory with `dim Z(S¹) = n` has values whose
dimensions at the two ends of an elementary cobordism differ by the factor `n`: one circle is
added or removed.  Hence no morphism from an object to itself is elementary: not the
identities (no piece), not the exchange of two circles (a permutation cobordism), not the
surface of genus one with an incoming and an outgoing circle (two pieces).  The spheres with
two holes `M₂⁰` and `M₀²`, each a composite of two pieces, and the disjoint union of two discs
are not elementary either.

Generation: every morphism is a composite of elementary cobordisms and of permutation
cobordisms, the classes of the mapping cylinders of diffeomorphisms.

Morse theory: every elementary cobordism is the class of a surface which carries a Morse
function with exactly one critical point, so it is the class of an elementary cobordism in the
sense of Morse theory, `BordismB.IsElementaryCobordism`; that notion also admits the cylinders,
which have Morse functions without critical points and are not elementary here.
-/

namespace BordismB.ElementaryCobordismSanity

open CategoryTheory MonoidalCategory

universe u

variable {X Y : ClosedOrientedManifold 1}

/-! ### The four pieces and the cylinders -/

/-- The disc `M₁⁰` from the circle to the empty manifold is elementary. -/
theorem isElementary_cap : Hom.IsElementary (Hom.mk cap) :=
  Hom.IsElementary.cap

/-- The disc `M₀¹` from the empty manifold to the circle is elementary. -/
theorem isElementary_disc : Hom.IsElementary (Hom.mk disc) :=
  Hom.IsElementary.disc

/-- The pair of pants `M₁²` from one circle to two is elementary. -/
theorem isElementary_copants : Hom.IsElementary (Hom.mk copants) :=
  Hom.IsElementary.copants

/-- The pair of pants `M₂¹` from two circles to one is elementary. -/
theorem isElementary_pants : Hom.IsElementary (Hom.mk pants) :=
  Hom.IsElementary.pants

/-- The disjoint union of an elementary cobordism with an identity on the right is
elementary. -/
theorem isElementary_tensorHom_id {f : X ⟶ Y} (hf : Hom.IsElementary f)
    (Q : ClosedOrientedManifold 1) : Hom.IsElementary (f ⊗ₘ 𝟙 Q) :=
  hf.tensorHom_id Q

/-- The disjoint union of an identity with an elementary cobordism on the right is
elementary. -/
theorem isElementary_id_tensorHom (P : ClosedOrientedManifold 1) {f : X ⟶ Y}
    (hf : Hom.IsElementary f) : Hom.IsElementary (𝟙 P ⊗ₘ f) :=
  hf.id_tensorHom P

/-- The pair of pants between two cylinders, a cobordism from four circles to three, is
elementary. -/
theorem isElementary_id_tensor_pants_tensor_id :
    Hom.IsElementary ((𝟙 circle ⊗ₘ Hom.mk pants) ⊗ₘ 𝟙 circle) :=
  (Hom.IsElementary.pants.id_tensorHom circle).tensorHom_id circle

/-- Each of the four pieces, with `k` copies of the cylinder over the circle on its left and
`l` copies on its right, is elementary: here `k` circles are `S¹ ⊔ (S¹ ⊔ (⋯ ⊔ ∅))`, and their
identity is the disjoint union of `k` copies of the identity of the circle
(`circles_succ`, `id_tensorHom_id`). -/
theorem isElementary_circles_whisker (k l : ℕ) :
    Hom.IsElementary (((fun N : ClosedOrientedManifold 1 => circle ⊗ N)^[k] (𝟙_ _) ◁
        Hom.mk cap) ▷ (fun N : ClosedOrientedManifold 1 => circle ⊗ N)^[l] (𝟙_ _)) ∧
      Hom.IsElementary (((fun N : ClosedOrientedManifold 1 => circle ⊗ N)^[k] (𝟙_ _) ◁
        Hom.mk disc) ▷ (fun N : ClosedOrientedManifold 1 => circle ⊗ N)^[l] (𝟙_ _)) ∧
      Hom.IsElementary (((fun N : ClosedOrientedManifold 1 => circle ⊗ N)^[k] (𝟙_ _) ◁
        Hom.mk copants) ▷ (fun N : ClosedOrientedManifold 1 => circle ⊗ N)^[l] (𝟙_ _)) ∧
      Hom.IsElementary (((fun N : ClosedOrientedManifold 1 => circle ⊗ N)^[k] (𝟙_ _) ◁
        Hom.mk pants) ▷ (fun N : ClosedOrientedManifold 1 => circle ⊗ N)^[l] (𝟙_ _)) :=
  ⟨(Hom.IsElementary.cap.whiskerLeft _).whiskerRight _,
    (Hom.IsElementary.disc.whiskerLeft _).whiskerRight _,
    (Hom.IsElementary.copants.whiskerLeft _).whiskerRight _,
    (Hom.IsElementary.pants.whiskerLeft _).whiskerRight _⟩

/-- `k + 1` circles are the disjoint union of a circle with `k` circles, so by
`id_tensorHom_id` their identity is the disjoint union of the cylinder `1_S` with the identity
of `k` circles. -/
theorem circles_succ (k : ℕ) :
    (fun N : ClosedOrientedManifold 1 => circle ⊗ N)^[k + 1] (𝟙_ _) =
      circle ⊗ (fun N : ClosedOrientedManifold 1 => circle ⊗ N)^[k] (𝟙_ _) :=
  Function.iterate_succ_apply' _ _ _

/-- The identity of a disjoint union of two manifolds is the disjoint union of their
identities: the cylinder over two circles is two copies of the cylinder over the circle. -/
theorem id_tensorHom_id (P Q : ClosedOrientedManifold 1) : 𝟙 P ⊗ₘ 𝟙 Q = 𝟙 (P ⊗ Q) :=
  MonoidalCategory.id_tensorHom_id P Q

/-- Every closed oriented one-dimensional manifold is a disjoint union of finitely many
circles: it is isomorphic, by the class of a diffeomorphism, to `S¹ ⊔ (S¹ ⊔ (⋯ ⊔ ∅))`. -/
theorem exists_iso_circles (P : ClosedOrientedManifold 1) :
    ∃ k : ℕ, Nonempty ((fun N : ClosedOrientedManifold 1 => circle ⊗ N)^[k] (𝟙_ _) ≅ P) := by
  have := connectedSpace_circle
  obtain ⟨k, φ, hφ⟩ := ClosedOrientedManifold.exists_diffeomorph_iterate_sum circle P
  exact ⟨k, ⟨ClosedOrientedManifold.isoOfDiffeo φ hφ⟩⟩

/-- Adding the identity of the empty manifold, no cylinder at all, only relabels the ends. -/
theorem whiskerRight_unit (f : X ⟶ Y) :
    f ▷ 𝟙_ (ClosedOrientedManifold 1) = (ρ_ X).hom ≫ f ≫ (ρ_ Y).inv :=
  MonoidalCategory.whiskerRight_id f

/-! ### What is not elementary -/

/-- The dimensions of the values of a two-dimensional field theory at the two ends of an
elementary cobordism differ by the factor `dim Z(S¹)`. -/
theorem finrank_obj_of_isElementary {K : Type u} [Field K] (Z : TQFT 1 (ModuleCat.{u} K))
    {f : X ⟶ Y} (hf : Hom.IsElementary f) :
    Module.finrank K (Z.obj Y) = Module.finrank K (Z.obj circle) * Module.finrank K (Z.obj X) ∨
      Module.finrank K (Z.obj X) =
        Module.finrank K (Z.obj circle) * Module.finrank K (Z.obj Y) :=
  hf.finrank_obj Z

/-- No morphism from an object to itself is elementary. -/
theorem not_isElementary_of_endo (f : X ⟶ X) : ¬ Hom.IsElementary f :=
  Hom.not_isElementary_of_endo f

/-- The identity cobordism of the circle, the cylinder `1_S`, is not elementary: it contains
none of the four pieces. -/
theorem not_isElementary_id_circle : ¬ Hom.IsElementary (𝟙 circle) :=
  Hom.not_isElementary_of_endo _

/-- No identity cobordism is elementary. -/
theorem not_isElementary_id (P : ClosedOrientedManifold 1) : ¬ Hom.IsElementary (𝟙 P) :=
  Hom.not_isElementary_of_endo _

/-- The exchange of two circles, a permutation cobordism, is not elementary. -/
theorem not_isElementary_braiding : ¬ Hom.IsElementary (β_ circle circle).hom :=
  Hom.not_isElementary_of_endo _

/-- The surface of genus one with one incoming and one outgoing circle, the reversed pair of
pants followed by the pair of pants, is not elementary: it consists of two pieces. -/
theorem not_isElementary_copants_comp_pants :
    ¬ Hom.IsElementary (Hom.mk copants ≫ Hom.mk pants : circle ⟶ circle) :=
  Hom.not_isElementary_of_endo _

/-- The sphere with two holes `M₂⁰`, from two circles to the empty manifold, is the pair of
pants followed by the cap; it is not elementary. -/
theorem not_isElementary_pants_comp_cap :
    ¬ Hom.IsElementary (Hom.mk pants ≫ Hom.mk cap : circle ⊗ circle ⟶ 𝟙_ _) := by
  intro hf
  obtain ⟨Z, hZ⟩ := TQFT.exists_finrank_obj_circle_eq_two
  have h := hf.finrank_obj Z
  rw [TQFT.finrank_obj_tensor, TQFT.finrank_obj_unit, hZ] at h
  omega

/-- The sphere with two holes `M₀²`, from the empty manifold to two circles, is the disc
followed by the reversed pair of pants; it is not elementary. -/
theorem not_isElementary_disc_comp_copants :
    ¬ Hom.IsElementary (Hom.mk disc ≫ Hom.mk copants : 𝟙_ _ ⟶ circle ⊗ circle) := by
  intro hf
  obtain ⟨Z, hZ⟩ := TQFT.exists_finrank_obj_circle_eq_two
  have h := hf.finrank_obj Z
  rw [TQFT.finrank_obj_tensor, TQFT.finrank_obj_unit, hZ] at h
  omega

/-- The disjoint union of two discs consists of two pieces and is not elementary. -/
theorem not_isElementary_disc_tensor_disc :
    ¬ Hom.IsElementary (Hom.mk disc ⊗ₘ Hom.mk disc) := by
  intro hf
  obtain ⟨Z, hZ⟩ := TQFT.exists_finrank_obj_circle_eq_two
  have h1 : Module.finrank ℚ (Z.obj (ClosedOrientedManifold.empty 1)) = 1 :=
    TQFT.finrank_obj_unit Z
  have h := hf.finrank_obj Z
  rw [TQFT.finrank_obj_tensor, TQFT.finrank_obj_tensor, h1, hZ] at h
  omega

/-! ### Generation -/

/-- Every two-dimensional cobordism is a composite of elementary cobordisms and of permutation
cobordisms: a class of morphisms which contains the elementary cobordisms and the classes of
the mapping cylinders of the orientation-preserving diffeomorphisms, and which is closed under
composition, contains every morphism. -/
theorem induction_isElementary {p : ∀ {X Y : ClosedOrientedManifold 1}, (X ⟶ Y) → Prop}
    (hel : ∀ {X Y : ClosedOrientedManifold 1} (f : X ⟶ Y), Hom.IsElementary f → p f)
    (hdiff : ∀ {X Y : ClosedOrientedManifold 1} (φ hφ), p (Hom.ofDiffeo φ hφ : X ⟶ Y))
    (hcomp : ∀ {X Y Z : ClosedOrientedManifold 1} (f : X ⟶ Y) (g : Y ⟶ Z),
      p f → p g → p (f ≫ g))
    (f : X ⟶ Y) : p f :=
  Hom.induction_isElementary hel hdiff hcomp f

/-! ### Elementary cobordisms of Morse theory -/

open scoped Manifold ContDiff in
/-- Every elementary cobordism is the class of a surface with a Morse function that has at most
one critical point, and so of an elementary cobordism in the sense of Morse theory
(`BordismB.IsElementaryCobordism`): the four pieces have Morse functions with one critical
point, and a disjoint union with a cylinder adds none. -/
theorem exists_isElementaryCobordism {f : X ⟶ Y} (hf : Hom.IsElementary f) :
    ∃ W : BordismB X Y, Hom.mk W = f ∧ W.IsElementaryCobordism := by
  have key : ∃ (W : BordismB X Y) (F : W.carrier → ℝ), Hom.mk W = f ∧ IsMorseOn W F 0 1 ∧
      (criticalSet W F).Subsingleton := by
    induction hf with
    | cap =>
      obtain ⟨F, p, hF, hc, -⟩ :=
        exists_isMorseOn_cap (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
      exact ⟨cap, F, rfl, hF, hc ▸ Set.subsingleton_singleton⟩
    | disc =>
      obtain ⟨F, p, hF, hc, -⟩ :=
        exists_isMorseOn_disc (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
      exact ⟨disc, F, rfl, hF, hc ▸ Set.subsingleton_singleton⟩
    | copants =>
      obtain ⟨F, p, hF, hc, -⟩ :=
        exists_isMorseOn_copants (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
      exact ⟨copants, F, rfl, hF, hc ▸ Set.subsingleton_singleton⟩
    | pants =>
      obtain ⟨F, p, σ, hF, hc, -⟩ :=
        exists_isMorseOn_pants (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
      exact ⟨pants, F, rfl, hF, hc ▸ Set.subsingleton_singleton⟩
    | whiskerLeft P _ ih =>
      obtain ⟨W, F, rfl, hF, hc⟩ := ih
      obtain ⟨G, hG, hcG⟩ := exists_isMorseOn_cylinder P (a := 0) (t := 1) one_pos
      refine ⟨(cylinder P).sum W, Sum.elim G F, rfl, hG.sum hF, ?_⟩
      rw [criticalSet_sum hG hF, hcG, Set.image_empty, Set.empty_union]
      exact hc.image _
    | whiskerRight _ Q ih =>
      obtain ⟨W, F, rfl, hF, hc⟩ := ih
      obtain ⟨G, hG, hcG⟩ := exists_isMorseOn_cylinder Q (a := 0) (t := 1) one_pos
      refine ⟨W.sum (cylinder Q), Sum.elim F G, rfl, hF.sum hG, ?_⟩
      rw [criticalSet_sum hF hG, hcG, Set.image_empty, Set.union_empty]
      exact hc.image _
  obtain ⟨W, F, hW, h, hc⟩ := key
  refine ⟨W, hW, 0, 1, F, h.lt, h.contMDiff, h.apply_mem_Icc, ?_, ?_,
    fun x hx => ⟨?_, h.nondegenerate x hx⟩, hc⟩
  · ext x
    exact ⟨fun hx => h.mem_image_inCollar_of_apply_eq hx,
      by rintro ⟨p, hp, rfl⟩; exact h.apply_inCollar_of_eq_zero hp⟩
  · ext x
    exact ⟨fun hx => h.mem_image_outCollar_of_apply_eq hx,
      by rintro ⟨p, hp, rfl⟩; exact h.apply_outCollar_of_eq_zero hp⟩
  · exact ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right
      (h.not_mem_boundary_of_mem_criticalSet hx)

end BordismB.ElementaryCobordismSanity
