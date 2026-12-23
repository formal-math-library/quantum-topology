/-
Homotopies along collars.
-/
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Rim
import Canon.Lemmas.BordismPresentation.Signature.Model.Good

/-!
# Homotopies along collars

A homotopy of the boundary of a space with a collar extends to the space, a motion of the collar
coordinate extends by the identity, and three families of maps of the pieces of a closed-up
surface which agree at the two seams are one family.

## Main results

* `BordismPresentation.Signature.exists_extension_of_homotopy`: extending a homotopy.
* `BordismPresentation.Signature.exists_collar_motion`: moving points along the collar lines.
* `BordismB.CSig.Hom.exists_map_prod`: maps out of a closed-up surface with a parameter.
* `BordismB.CSig.Hom.eq_cases`: a closed-up surface is covered by its three pieces.
-/

open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

namespace BordismPresentation.Signature

open Manifold

variable {W M Y : Type} [TopologicalSpace W] [T2Space W] [TopologicalSpace M] [CompactSpace M]
  [TopologicalSpace Y] {c : EuclideanHalfSpace 1 × M → W}

/-- The part of a collar up to the height `1` and the complement of its part below the height `1`
are closed, cover the space and meet at the height `1`. -/
theorem isClosedEmbedding_collar_unit (hc : IsOpenEmbedding c) :
    IsClosedEmbedding (fun q : Icc (0 : ℝ) 1 × M => c (halfLineMk (q.1 : ℝ), q.2)) ∧
      IsClosedEmbedding (Subtype.val : ↥(c '' {p | halfLineCoord p.1 < 1})ᶜ → W) ∧
      (range (fun q : Icc (0 : ℝ) 1 × M => c (halfLineMk (q.1 : ℝ), q.2)) ∪
        range (Subtype.val : ↥(c '' {p | halfLineCoord p.1 < 1})ᶜ → W) = univ) ∧
      ∀ (u : Icc (0 : ℝ) 1) (x : M) (w : ↥(c '' {p | halfLineCoord p.1 < 1})ᶜ),
        c (halfLineMk (u : ℝ), x) = w → (u : ℝ) = 1 := by
  have hopen : IsOpen (c '' {p | halfLineCoord p.1 < 1}) :=
    hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  refine ⟨Continuous.isClosedEmbedding (hc.continuous.comp
      ((continuous_halfLineMk.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)) fun a b hab => ?_,
    hopen.isClosed_compl.isClosedEmbedding_subtypeVal, ?_, fun u x w hw => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hc.injective hab)
    refine Prod.ext (Subtype.ext ?_) h₂
    simpa [a.1.2.1, b.1.2.1] using congrArg halfLineCoord h₁
  · refine eq_univ_of_forall fun w => ?_
    by_cases h : w ∈ c '' {p | halfLineCoord p.1 < 1}
    · obtain ⟨⟨t, x⟩, ht, rfl⟩ := h
      exact Or.inl ⟨(⟨halfLineCoord t, halfLineCoord_nonneg t, le_of_lt ht⟩, x), by simp⟩
    · exact Or.inr ⟨⟨w, h⟩, rfl⟩
  · refine le_antisymm u.2.2 (not_lt.1 fun h => w.2 ⟨(halfLineMk (u : ℝ), x), ?_, hw⟩)
    show halfLineCoord (halfLineMk (u : ℝ)) < 1
    rwa [halfLineCoord_mk_of_nonneg u.2.1]

/-- **Extending a homotopy.**  A homotopy of the restriction of a map to the boundary of a collar
ends in the restriction of a map. -/
theorem exists_extension_of_homotopy (hc : IsOpenEmbedding c) {r : W → Y} (hr : Continuous r)
    {H : Icc (0 : ℝ) 1 × M → Y} (hH : Continuous H)
    (hH0 : ∀ x, H (0, x) = r (c (halfLineMk 0, x))) :
    ∃ r' : W → Y, Continuous r' ∧ ∀ x, r' (c (halfLineMk 0, x)) = H (1, x) := by
  obtain ⟨he, he', hcov, hmeet⟩ := isClosedEmbedding_collar_unit hc
  let u : Icc (0 : ℝ) 1 × M → Y := fun q => if (q.1 : ℝ) ≤ 1 / 2 then
    H (projIcc 0 1 zero_le_one (1 - 2 * (q.1 : ℝ)), q.2)
      else r (c (halfLineMk (2 * (q.1 : ℝ) - 1), q.2))
  have hu : Continuous u := by
    refine continuous_if_le (continuous_subtype_val.comp continuous_fst) continuous_const
      (Continuous.continuousOn (hH.comp ?_)) (Continuous.continuousOn (hr.comp (hc.continuous.comp
        ((continuous_halfLineMk.comp (by fun_prop)).prodMk continuous_snd)))) fun q hq => ?_
    · exact (continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd
    · rw [show (q.1 : ℝ) = 1 / 2 from hq]
      rw [projIcc_of_le_left _ (by norm_num)]
      refine (hH0 q.2).trans ?_
      norm_num
  obtain ⟨w, hw, hw₁, -⟩ := exists_continuous_of_images he he' continuous_id
    (fun x => hcov.ge (mem_univ x)) hu (hr.comp continuous_subtype_val) fun q w hqw => by
      have h1 : (q.1 : ℝ) = 1 := hmeet q.1 q.2 w hqw
      show u q = r w.1
      simp only [← hqw, u, h1]
      norm_num
  refine ⟨w, hw, fun x => (hw₁ _ ((0 : Icc (0 : ℝ) 1), x) (by simp)).trans ?_⟩
  simp [u, projIcc_right]

/-- **Moving points along collar lines**: a motion of the coordinate which is still at the
height `1` extends by the identity off the part of the collar below that height. -/
theorem exists_collar_motion (hc : IsOpenEmbedding c)
    {κ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × M → EuclideanHalfSpace 1} (hκ : Continuous κ)
    (hκ1 : ∀ s x, κ (s, 1, x) = halfLineMk 1) :
    ∃ K : Icc (0 : ℝ) 1 × W → W, Continuous K ∧
      (∀ s u x, K (s, c (halfLineMk ((u : Icc (0 : ℝ) 1) : ℝ), x)) = c (κ (s, u, x), x)) ∧
      ∀ s w, w ∉ c '' {p | halfLineCoord p.1 < 1} → K (s, w) = w := by
  obtain ⟨he, he', hcov, hmeet⟩ := isClosedEmbedding_collar_unit hc
  obtain ⟨K, hK, hK₁, hK₂⟩ := exists_continuous_of_images
    ((IsClosedEmbedding.id (X := Icc (0 : ℝ) 1)).prodMap he)
    ((IsClosedEmbedding.id (X := Icc (0 : ℝ) 1)).prodMap he') continuous_id
    (fun x => by
      rcases hcov.ge (mem_univ x.2) with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact Or.inl ⟨(x.1, q), Prod.ext rfl hq⟩
      · exact Or.inr ⟨(x.1, q), Prod.ext rfl hq⟩)
    (u := fun p => c (κ p, p.2.2)) (hc.continuous.comp (hκ.prodMk (by fun_prop)))
    (v := fun p => (p.2 : W)) (by fun_prop) fun p q hpq => by
      obtain ⟨hs, hw⟩ := Prod.ext_iff.1 hpq
      have h1 : p.2.1 = 1 := Subtype.ext (hmeet _ _ _ hw)
      refine Eq.trans ?_ hw
      show c (κ p, p.2.2) = c (halfLineMk (p.2.1 : ℝ), p.2.2)
      rw [show p = (p.1, 1, p.2.2) from Prod.ext rfl (Prod.ext h1 rfl), hκ1]
      simp
  exact ⟨K, hK, fun s u x => hK₁ _ (s, u, x) rfl, fun s w hw => hK₂ _ (s, ⟨w, hw⟩) rfl⟩

end BordismPresentation.Signature

namespace BordismB.CSig

open BordismPresentation.Signature

variable {A B : Obj}

/-- Every point of a closed-up surface lies in one of its three pieces. -/
theorem Hom.eq_cases (f : Hom A B) (q : f.closed.carrier) :
    (∃ p, f.inclIn p = q) ∨ (∃ p, f.inclBordism p = q) ∨ ∃ p, f.inclOut p = q := by
  obtain ⟨G, a₁, a₂, c, hG, hC, eI, eS⟩ := f.isClosedUp
  rcases hC.range_union.ge (mem_univ q) with ⟨g, rfl⟩ | ⟨p, rfl⟩
  · rcases hG.range_union.ge (mem_univ g) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨p, congrFun eI p⟩
    · exact Or.inr (Or.inl ⟨p, congrFun eS p⟩)
  · exact Or.inr (Or.inr ⟨p, rfl⟩)

/-- The collar of the boundary of the bounding 3-manifold of a 1-morphism is an open
embedding. -/
theorem Hom.isOpenEmbedding_targetCollar (f : Hom A B) :
    IsOpenEmbedding f.bounding.targetCollar :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    f.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous
    f.bounding.injective_targetCollar f.bounding.isLocalDiffeomorph_targetCollar.isOpenMap

/-- **Maps out of a closed-up surface with a parameter**: three families of maps of the pieces
which agree at the two seams are one family. -/
theorem Hom.exists_map_prod (f : Hom A B) {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
    {φI : T × A.bounding.carrier → Y} {φS : T × f.bordism.carrier → Y}
    {φO : T × B.bounding.carrier → Y} (hI : Continuous φI) (hS : Continuous φS)
    (hO : Continuous φO)
    (hIS : ∀ t y, φI (t, A.bounding.outEnd y) = φS (t, f.bordism.inEnd y))
    (hSO : ∀ t y, φS (t, f.bordism.outEnd y) = φO (t, B.bounding.outEnd y)) :
    ∃ φ : T × f.closed.carrier → Y, Continuous φ ∧
      (∀ t p, φ (t, f.inclIn p) = φI (t, p)) ∧ (∀ t p, φ (t, f.inclBordism p) = φS (t, p)) ∧
      ∀ t p, φ (t, f.inclOut p) = φO (t, p) := by
  obtain ⟨G, a₁, a₂, c, hG, hC, eI, eS⟩ := f.isClosedUp
  obtain ⟨ε, hε, ho⟩ := hG.exists_outCollar
  have cl : ∀ {X Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Z] [T2Space Z]
      {j : X → Z}, Continuous j → Injective j → IsClosedEmbedding (Prod.map (id : T → T) j) :=
    fun hj hi => IsClosedEmbedding.id.prodMap (hj.isClosedEmbedding hi)
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := exists_continuous_of_images (cl hG.continuous_left hG.injective_left)
    (cl hG.continuous_right hG.injective_right) continuous_id
    (fun x => by
      rcases hG.range_union.ge (mem_univ x.2) with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact Or.inl ⟨(x.1, q), Prod.ext rfl hq⟩
      · exact Or.inr ⟨(x.1, q), Prod.ext rfl hq⟩) hI hS fun p q hpq => by
      obtain ⟨t, p⟩ := p
      obtain ⟨t', q⟩ := q
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 hpq
      obtain ⟨y, rfl, rfl⟩ := (hG.eq_iff _ _).1 h
      exact hIS t y
  obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := exists_continuous_of_images (cl hC.continuous_left hC.injective_left)
    (cl hC.continuous_right hC.injective_right) continuous_id
    (fun x => by
      rcases hC.range_union.ge (mem_univ x.2) with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact Or.inl ⟨(x.1, q), Prod.ext rfl hq⟩
      · exact Or.inr ⟨(x.1, q), Prod.ext rfl hq⟩) hψ hO fun p q hpq => by
      obtain ⟨t, p⟩ := p
      obtain ⟨t', q⟩ := q
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 hpq
      obtain ⟨y, rfl, rfl⟩ := (hC.eq_iff _ _).1 h
      refine ((hψ₂ _ (t, f.bordism.outEnd y) ?_).trans (hSO t y))
      exact Prod.ext rfl (ho _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε y)).symm
  refine ⟨φ, hφ, fun t p => ?_, fun t p => ?_, fun t p => hφ₂ _ (t, p) rfl⟩
  · rw [congrFun eI p]
    exact (hφ₁ _ (t, a₁ p) rfl).trans (hψ₁ _ (t, p) rfl)
  · rw [congrFun eS p]
    exact (hφ₁ _ (t, a₂ p) rfl).trans (hψ₂ _ (t, p) rfl)

end BordismB.CSig

end
