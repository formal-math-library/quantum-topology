import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.Bordism.Higher.Submanifold

/-!
# Gluing two families along the hyperplane of the first coordinate

Two structured families which coincide in an open neighbourhood of the hyperplane `x₀ = 0` and
whose structures coincide on the hyperplane give a structured family which is the first one where
`0 ≤ x₀` and the second one where `x₀ ≤ 0`.

## Main results

* `CobordismSingularities.Walls.exists_pBordSimplex_glue`: the glued family.
* `CobordismSingularities.Walls.exists_strSimplex_glue`: the glued structured family.
-/

open Bundle HigherBord

namespace CobordismSingularities.Walls

noncomputable section

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- Two sets that coincide in an open set have the same images there in the ambient space. -/
theorem exists_isOpen_image_inter_eq {M N U : Set (Total r d l)} (hU : IsOpen U)
    (h : M ∩ U = N ∩ U) : ∃ W : Set (Ambient r d l), IsOpen W ∧ Total.toAmbient ⁻¹' W = U ∧
      Total.toAmbient '' M ∩ W = Total.toAmbient '' N ∩ W := by
  obtain ⟨W, hW, hWU⟩ := Total.isInducing_toAmbient.isOpen_iff.1 hU
  refine ⟨W, hW, hWU, ?_⟩
  rw [← Set.image_inter_preimage, ← Set.image_inter_preimage, hWU, h]

/-- **The glued family.** Two families with the same intervals that coincide in an open
neighbourhood `W` of the hyperplane glue to the family which is the first one on the half-space
and the second one on the opposite half-space; near each point it is one of the two. -/
theorem exists_pBordSimplex_glue (σ τ : PBordSimplex (r + 1) n d k l) (hI : τ.I = σ.I)
    {W : Set (Total (r + 1) d l)} (hW : IsOpen W)
    (hplane : ∀ x : Total (r + 1) d l, x.2 ∈ boxFamily σ.I → x.1 0 = 0 → x ∈ W)
    (hagree : σ.M ∩ W = τ.M ∩ W) :
    ∃ ρ : PBordSimplex (r + 1) n d k l, ρ.I = σ.I ∧
      ρ.M = σ.M ∩ {x | 0 ≤ x.1 0} ∪ τ.M ∩ {x | x.1 0 ≤ 0} ∧
      (∀ x ∈ ρ.M, 0 ≤ x.1 0 → x ∈ σ.M ∧ verticalSpace ρ.M x = verticalSpace σ.M x) ∧
      ∀ x ∈ ρ.M, x.1 0 ≤ 0 → x ∈ τ.M ∧ verticalSpace ρ.M x = verticalSpace τ.M x := by
  let M : Set (Total (r + 1) d l) := σ.M ∩ {x | 0 ≤ x.1 0} ∪ τ.M ∩ {x | x.1 0 ≤ 0}
  have hx0 : Continuous fun x : Total (r + 1) d l => x.1 0 :=
    (continuous_apply 0).comp continuous_fst
  let U : Set (Total (r + 1) d l) := {x | 0 < x.1 0} ∪ W
  let V : Set (Total (r + 1) d l) := {x | x.1 0 < 0} ∪ W
  have hbox : ∀ x ∈ M, x.2 ∈ boxFamily σ.I := fun x hx =>
    hx.elim (fun h => σ.subset_box x h.1) fun h => hI ▸ τ.subset_box x h.1
  have hU : σ.M ∩ U = M ∩ U := by
    ext x
    refine ⟨fun ⟨hx, hxU⟩ => ⟨?_, hxU⟩, fun ⟨hx, hxU⟩ => ⟨?_, hxU⟩⟩
    · rcases le_or_gt 0 (x.1 0) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨((Set.ext_iff.1 hagree x).1
          ⟨hx, hxU.resolve_left (not_lt.2 h.le :)⟩).1, h.le⟩
    · rcases hx with h | h
      · exact h.1
      · exact ((Set.ext_iff.1 hagree x).2
          ⟨h.1, hxU.resolve_left fun hh => not_le.2 (show 0 < x.1 0 from hh) h.2⟩).1
  have hV : τ.M ∩ V = M ∩ V := by
    ext x
    refine ⟨fun ⟨hx, hxV⟩ => ⟨?_, hxV⟩, fun ⟨hx, hxV⟩ => ⟨?_, hxV⟩⟩
    · rcases le_or_gt (x.1 0) 0 with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨((Set.ext_iff.1 hagree x).2
          ⟨hx, hxV.resolve_left (not_lt.2 h.le :)⟩).1, h.le⟩
    · rcases hx with h | h
      · exact ((Set.ext_iff.1 hagree x).1
          ⟨h.1, hxV.resolve_left fun hh => not_le.2 (show x.1 0 < 0 from hh) h.2⟩).1
      · exact h.1
  have hmemU : ∀ x ∈ M, 0 ≤ x.1 0 → x ∈ U := fun x hx h =>
    h.eq_or_lt.elim (fun h0 => Or.inr (hplane x (hbox x hx) h0.symm)) Or.inl
  have hmemV : ∀ x ∈ M, x.1 0 ≤ 0 → x ∈ V := fun x hx h =>
    h.eq_or_lt.elim (fun h0 => Or.inr (hplane x (hbox x hx) h0)) Or.inl
  obtain ⟨A, hA, hAU, hAM⟩ :=
    exists_isOpen_image_inter_eq ((isOpen_lt continuous_const hx0).union hW) hU
  obtain ⟨B, hB, hBV, hBM⟩ :=
    exists_isOpen_image_inter_eq ((isOpen_lt hx0 continuous_const).union hW) hV
  have hσA : ∀ x ∈ M, 0 ≤ x.1 0 → x ∈ σ.M ∧ x.toAmbient ∈ A := fun x hx h =>
    ⟨((Set.ext_iff.1 hU x).2 ⟨hx, hmemU x hx h⟩).1,
      (Set.ext_iff.1 hAU x).2 (hmemU x hx h)⟩
  have hτB : ∀ x ∈ M, x.1 0 ≤ 0 → x ∈ τ.M ∧ x.toAmbient ∈ B := fun x hx h =>
    ⟨((Set.ext_iff.1 hV x).2 ⟨hx, hmemV x hx h⟩).1,
      (Set.ext_iff.1 hBV x).2 (hmemV x hx h)⟩
  let ρ : PBordSimplex (r + 1) n d k l :=
    { I := σ.I
      M := M
      subset_box := hbox
      isBounded := by
        refine (σ.isBounded.union τ.isBounded).subset ?_
        rintro _ ⟨x, hx | hx, rfl⟩
        · exact Or.inl ⟨x, hx.1, rfl⟩
        · exact Or.inr ⟨x, hx.1, rfl⟩
      isClosed := fun x hx hb => by
        rw [show M = σ.M ∩ {x | 0 ≤ x.1 0} ∪ τ.M ∩ {x | x.1 0 ≤ 0} from rfl, closure_union] at hx
        rcases hx with h | h
        · exact Or.inl ⟨σ.isClosed x (closure_mono Set.inter_subset_left h) hb,
            closure_minimal Set.inter_subset_right (isClosed_le continuous_const hx0) h⟩
        · exact Or.inr ⟨τ.isClosed x (closure_mono Set.inter_subset_left h) (hI.symm ▸ hb),
            closure_minimal Set.inter_subset_right (isClosed_le hx0 continuous_const) h⟩
      proper := fun K hK hKc => by
        rw [show M = σ.M ∩ {x | 0 ≤ x.1 0} ∪ τ.M ∩ {x | x.1 0 ≤ 0} from rfl,
          Set.union_inter_distrib_right, Set.inter_right_comm, Set.inter_right_comm τ.M]
        exact ((σ.proper K hK hKc).inter_right (isClosed_le continuous_const hx0)).union
          ((τ.proper K (hI.symm ▸ hK) hKc).inter_right (isClosed_le hx0 continuous_const))
      submersion := fun x hx => by
        rcases le_total 0 (x.1 0) with h | h
        · exact (σ.submersion x (hσA x hx h).1).congr_inter hA (hσA x hx h).2 hAM
        · exact (τ.submersion x (hτB x hx h).1).congr_inter hB (hτB x hx h).2 hBM
      cut_submersive := fun i j x hx h1 h2 => by
        rcases le_total 0 (x.1 0) with h | h
        · exact (σ.cut_submersive i j x (hσA x hx h).1 h1 h2).congr_inter hA (hσA x hx h).2 hAM
        · exact (τ.cut_submersive i j x (hτB x hx h).1 (hI.symm ▸ h1) (hI.symm ▸ h2)).congr_inter
            hB (hτB x hx h).2 hBM }
  exact ⟨ρ, rfl, rfl,
    fun x hx h => ⟨(hσA x hx h).1, (verticalSpace_congr_inter hA (hσA x hx h).2 hAM).symm⟩,
    fun x hx h => ⟨(hτB x hx h).1, (verticalSpace_congr_inter hB (hτB x hx h).2 hBM).symm⟩⟩

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- **Gluing along the hyperplane.** Two structured families with the same intervals that coincide
in an open neighbourhood `W` of the hyperplane and have the same graphs on it glue to a structured
family whose graph is that of the first one on the half-space and that of the second one on the
opposite half-space. -/
theorem exists_strSimplex_glue (σ τ : StrSimplex F E (r + 1) n d k l) (hI : τ.I = σ.I)
    {W : Set (Total (r + 1) d l)} (hW : IsOpen W)
    (hplane : ∀ x : Total (r + 1) d l, x.2 ∈ boxFamily σ.I → x.1 0 = 0 → x ∈ W)
    (hagree : σ.M ∩ W = τ.M ∩ W)
    (hwall : ∀ z : GraphInf F E d l, z.1.1.1 0 = 0 → (z ∈ σ.graphInf ↔ z ∈ τ.graphInf)) :
    ∃ ρ : StrSimplex F E (r + 1) n d k l, ρ.I = σ.I ∧
      ρ.M = σ.M ∩ {x | 0 ≤ x.1 0} ∪ τ.M ∩ {x | x.1 0 ≤ 0} ∧
      ρ.graphInf = σ.graphInf ∩ GraphInf.halfSpace F E d l ∪
        τ.graphInf ∩ {z | z.1.1.1 0 ≤ 0} := by
  classical
  obtain ⟨ρ₀, hρI, hρM, hp, hn⟩ :=
    exists_pBordSimplex_glue σ.toPBordSimplex τ.toPBordSimplex hI hW hplane hagree
  have hz : ∀ x : Total (r + 1) d l, x.toInf.1 0 = x.1 0 := fun x => by
    simp [Total.toInf, extendZero]
  let P : ∀ (q : verticalBundle ρ₀.M), 0 ≤ q.1.1.1 0 → verticalBundle σ.M := fun q h =>
    ⟨q.1, (hp _ q.2.1 h).1, (hp _ q.2.1 h).2 ▸ q.2.2⟩
  let N : ∀ (q : verticalBundle ρ₀.M), q.1.1.1 0 ≤ 0 → verticalBundle τ.M := fun q h =>
    ⟨q.1, (hn _ q.2.1 h).1, (hn _ q.2.1 h).2 ▸ q.2.2⟩
  have hsame : ∀ (q : verticalBundle ρ₀.M) (h : 0 ≤ q.1.1.1 0) (h' : q.1.1.1 0 ≤ 0),
      σ.total (P q h) = τ.total (N q h') := fun q h h' => by
    obtain ⟨q', hq'⟩ := (hwall _ ((hz _).trans (le_antisymm h' h))).1 ⟨P q h, rfl⟩
    have h1 : q'.1.1 = q.1.1 := Total.toInf_injective (congrArg (fun y => y.1.1) hq' :)
    have h2 : q'.1.2 = q.1.2 := Prod.ext
      (extendZero_injective _ (congrArg (fun y => y.1.2.1) hq' :))
      (congrArg (fun y => y.1.2.2) hq' :)
    obtain rfl : q' = N q h' := Subtype.ext (Prod.ext h1 h2)
    exact (congrArg Prod.snd hq' :).symm
  have hex : ∀ x : ρ₀.M, ∃ (a : X) (e : verticalSpace ρ₀.M x.1 ≃ₗ[ℝ] E a),
      ∀ u : verticalSpace ρ₀.M x.1,
        (∀ h : 0 ≤ x.1.1 0,
          TotalSpace.mk' F a (e u) = σ.total (P ⟨(x.1, u.1), x.2, u.2⟩ h)) ∧
        ∀ h : x.1.1 0 ≤ 0,
          TotalSpace.mk' F a (e u) = τ.total (N ⟨(x.1, u.1), x.2, u.2⟩ h) := fun x => by
    by_cases hx : 0 ≤ x.1.1 0
    · exact ⟨σ.base ⟨x.1, (hp _ x.2 hx).1⟩,
        (LinearEquiv.ofEq _ _ (hp _ x.2 hx).2).trans (σ.triv ⟨x.1, (hp _ x.2 hx).1⟩),
        fun u => ⟨fun _ => rfl, fun h => hsame ⟨(x.1, u.1), x.2, u.2⟩ hx h⟩⟩
    · exact ⟨τ.base ⟨x.1, (hn _ x.2 (not_le.1 hx).le).1⟩,
        (LinearEquiv.ofEq _ _ (hn _ x.2 (not_le.1 hx).le).2).trans
          (τ.triv ⟨x.1, (hn _ x.2 (not_le.1 hx).le).1⟩),
        fun u => ⟨fun h => absurd h hx, fun _ => rfl⟩⟩
  choose a e he using hex
  let G : verticalBundle ρ₀.M → TotalSpace F E := fun q =>
    TotalSpace.mk' F (a ⟨q.1.1, q.2.1⟩) (e ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)
  have hpG : ∀ q h, G q = σ.total (P q h) := fun q h => (he _ _).1 h
  have hnG : ∀ q h, G q = τ.total (N q h) := fun q h => (he _ _).2 h
  have hy : Continuous fun q : verticalBundle ρ₀.M => q.1.1.1 0 :=
    (continuous_apply 0).comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  have hG : Continuous G := by
    rw [← continuousOn_univ, ← show {q : verticalBundle ρ₀.M | 0 ≤ q.1.1.1 0} ∪
      {q | q.1.1.1 0 ≤ 0} = Set.univ from
        Set.eq_univ_of_forall fun q => le_total 0 (q.1.1.1 0)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_const hy)
      (isClosed_le hy continuous_const)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (σ.continuous_total.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _)).congr
          fun q => (hpG q.1 q.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (τ.continuous_total.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _)).congr
          fun q => (hnG q.1 q.2).symm
  have ha : Continuous a := by
    have h : Continuous fun x : ρ₀.M => G ⟨(x.1, 0), x.2, Submodule.zero_mem _⟩ :=
      hG.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
    exact (FiberBundle.continuous_proj F E).comp h
  refine ⟨StrSimplex.ofContinuous ρ₀ a ha e hG, hρI, hρM, ?_⟩
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    rcases le_total 0 (q.1.1.1 0) with h | h
    · exact Or.inl ⟨⟨P q h, Prod.ext rfl (hpG q h).symm⟩, h.trans (hz _).ge⟩
    · exact Or.inr ⟨⟨N q h, Prod.ext rfl (hnG q h).symm⟩, (hz _).le.trans h⟩
  · rintro (⟨⟨q, rfl⟩, h⟩ | ⟨⟨q, rfl⟩, h⟩)
    · have h' : 0 ≤ q.1.1.1 0 := le_of_le_of_eq h (hz _)
      have hx : q.1.1 ∈ ρ₀.M := hρM ▸ Or.inl ⟨q.2.1, h'⟩
      exact ⟨⟨q.1, hx, (hp _ hx h').2.symm ▸ q.2.2⟩, Prod.ext rfl (hpG _ h')⟩
    · have h' : q.1.1.1 0 ≤ 0 := (hz _).ge.trans h
      have hx : q.1.1 ∈ ρ₀.M := hρM ▸ Or.inr ⟨q.2.1, h'⟩
      exact ⟨⟨q.1, hx, (hn _ hx h').2.symm ▸ q.2.2⟩, Prod.ext rfl (hnG _ h')⟩

end

end CobordismSingularities.Walls
