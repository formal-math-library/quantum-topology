/-
The basis webs without partly convex clasps are a basis of the clasped web space.
-/
import Canon.Lemmas.AdditionalLemmas.B2Clasp.Code
import Canon.Lemmas.AdditionalLemmas.B2Clasp.LowWebs

/-!
# Bases of the clasped web spaces of the B2 spider

The basis webs in which a clasp `s` is not partly convex inject into the weight paths that are
highest on `s`.  So they are at most as many as the dimension of the webs modulo those that are cut
off from `s`, and the latter are spanned by the basis webs in which `s` is partly convex.  This
holds for all clasps at once, and the other basis webs form a basis of the clasped web space.

* `AdditionalLemmas.B2Clasp.cutOff_eq_span`: one clasp.
* `AdditionalLemmas.B2Clasp.span_partlyConvexWebs_le`: all clasps.
* `AdditionalLemmas.B2Clasp.linearIndependent_mk_basisWeb`: the basis.
-/

open CategoryTheory MonoidalCategory FurtherNotions.B2Clasp PresentedBicategory Skein Skein.B2
  Skein.PlanarWebSignature

namespace AdditionalLemmas.B2Clasp

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]
  {A s B : List Strand}

/-- The webs that are cut off from the clasp `s` are spanned by the basis webs in which it is partly
convex. -/
theorem cutOff_eq_span :
    cutOff q A s B = Submodule.span K
      (basisWeb q '' {c : BasisWeb (A ++ (s ++ B)) | IsPartlyConvexAt A s B c.1}) := by
  classical
  have hfin := finite_hom q (A ++ (s ++ B))
  obtain ⟨hli, -, -⟩ := basis_of_code (q := q) (exists_code_nonElliptic (A ++ (s ++ B)))
  have hspan := span_basisWeb_eq_top q (A ++ (s ++ B))
  have : Finite (BasisWeb (A ++ (s ++ B))) := hli.finite
  have := Fintype.ofFinite (BasisWeb (A ++ (s ++ B)))
  refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).symm
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨p, hp, hs⟩ := hc
    exact expandClass_mem_cutOff q hp hs
  · obtain ⟨code, hinj, hcode⟩ := exists_highestCode A s B
    have h1 := card_le_finrank_quotient q (A := A) (s := s) (B := B) (Finset.univ.image code)
      fun π hπ => by
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hπ
        exact hcode c
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_subtype_compl] at h1
    have h2 := Submodule.finrank_quotient_add_finrank (cutOff q A s B)
    have h3 : Module.finrank K (𝟙_ (Spider q) ⟶ ofWord q A ⊗ ofWord q s ⊗ ofWord q B) =
        Fintype.card (BasisWeb (A ++ (s ++ B))) :=
      Module.finrank_eq_card_basis (Module.Basis.mk hli hspan.ge)
    have h4 := finrank_span_eq_card
      (hli.comp (Subtype.val : {c : BasisWeb (A ++ (s ++ B)) // IsPartlyConvexAt A s B c.1} → _)
        Subtype.val_injective)
    have h5 := Fintype.card_subtype_le
      fun c : BasisWeb (A ++ (s ++ B)) => IsPartlyConvexAt A s B c.1
    rw [Set.range_comp, Subtype.range_val_subtype] at h4
    refine le_trans ?_ h4.ge
    omega

/-- The webs that the clasped web space kills are spanned by the basis webs with a partly convex
clasp. -/
theorem span_partlyConvexWebs_le (C : List (List Strand)) :
    Submodule.span K (partlyConvexWebs q C) ≤
      Submodule.span K (basisWeb q '' {c : BasisWeb C.flatten | HasPartlyConvexClasp C c.1}) := by
  have key (A s B : List Strand) {x : List Strand} (e : A ++ (s ++ B) = x)
      (e' : ofWord q A ⊗ ofWord q s ⊗ ofWord q B = ofWord q x) :
      (cutOff q A s B).map (Linear.rightComp K _ (eqToHom e')) =
        Submodule.span K (basisWeb q '' {c : BasisWeb x | IsPartlyConvexAt A s B c.1}) := by
    subst e
    rw [← cutOff_eq_span q]
    refine (congrArg (Submodule.map · _) (LinearMap.ext fun f => ?_)).trans (Submodule.map_id _)
    exact Category.comp_id f
  refine Submodule.span_le.2 ?_
  rintro _ ⟨A, B, s, t, rfl, y, z, hst, rfl⟩
  have h1 := (key _ _ _ (by simp) (ofWord_tensor_eq q rfl)).le
    (Submodule.mem_map_of_mem (Submodule.subset_span ⟨t, y, z, hst, rfl⟩))
  refine Submodule.span_mono (Set.image_mono ?_) (Eq.mp (congrArg (· ∈ _) ?_) h1)
  · exact fun c hc => ⟨A, B, s, rfl, hc⟩
  · simp

/-- **The basis of a clasped web space.**  The basis webs without partly convex clasps are linearly
independent in the clasped web space; they span it by `span_mk_basisWeb_eq_top`. -/
theorem linearIndependent_mk_basisWeb (C : List (List Strand)) :
    LinearIndependent K fun c : {c : BasisWeb C.flatten // ¬ HasPartlyConvexClasp C c.1} =>
      (Submodule.Quotient.mk (basisWeb q c.1) : ClaspedWebSpace q C) := by
  obtain ⟨hli, -, -⟩ := basis_of_code (q := q) (exists_code_nonElliptic C.flatten)
  refine (hli.comp _ Subtype.val_injective).map (f := Submodule.mkQ _) ?_
  rw [Submodule.ker_mkQ, Set.range_comp, Subtype.range_val_subtype]
  refine Disjoint.mono_right (span_partlyConvexWebs_le q C) (hli.disjoint_span_image ?_)
  exact Set.disjoint_left.2 fun c hc hc' => hc hc'

end

end AdditionalLemmas.B2Clasp
