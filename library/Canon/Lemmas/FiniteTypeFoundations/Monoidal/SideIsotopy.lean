/-
A horizontal isotopy of the side is absorbed by a collar.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.SideReparam

/-!
# Horizontal isotopies of the side

Two increasing families of embeddings of two intervals into one, juxtaposed, give a family of
increasing bijections of the interval.  An isotopy of the side which keeps the height and fixes
the rims extends over a collar, so cobordisms whose parametrisations differ by the first map of
such an isotopy are equivalent.

## Main results

* `FiniteTypeFoundations.exists_juxtaposedFamily`.
* `FiniteTypeFoundations.Cobordism.equivalent_of_sideIsotopy`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- The interval `[-1, 1]`. -/
private abbrev Seg : Type := Icc (-1 : ℝ) 1

/-- **Juxtaposed families.**  If `L` and `R` are continuous families, increasing in the first
variable, of embeddings of the interval as a left and a right part of the interval, and `r` sends a
parameter to the parameter to compare with, then the maps which carry the parts at `r b` to the
parts at `b` form a continuous family of bijections fixing the ends. -/
theorem exists_juxtaposedFamily {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (r : C(B, B)) (L R : C(Seg × B, Seg))
    (hL : ∀ b, StrictMono fun x => L (x, b)) (hR : ∀ b, StrictMono fun x => R (x, b))
    (hL0 : ∀ b, L (⟨-1, by simp⟩, b) = ⟨-1, by simp⟩)
    (hR1 : ∀ b, R (⟨1, by simp⟩, b) = ⟨1, by simp⟩)
    (hLR : ∀ b, L (⟨1, by simp⟩, b) = R (⟨-1, by simp⟩, b)) :
    ∃ Φ : C(Seg × B, Seg), (∀ x b, Φ (L (x, r b), b) = L (x, b)) ∧
      (∀ x b, Φ (R (x, r b), b) = R (x, b)) ∧ (∀ b, Function.Bijective fun x => Φ (x, b)) ∧
      ∀ b z, ∃ x, L (x, b) = z ∨ R (x, b) = z := by
  have htop : ∀ x : Seg, x ≤ ⟨1, by simp⟩ := fun x => x.2.2
  have hbot : ∀ x : Seg, ⟨-1, by simp⟩ ≤ x := fun x => x.2.1
  -- where a left and a right point meet
  have hmeet : ∀ b x y, L (x, b) = R (y, b) → x = ⟨1, by simp⟩ ∧ y = ⟨-1, by simp⟩ :=
    fun b x y e => by
      have h1 := (hL b).monotone (htop x)
      have h2 := (hR b).monotone (hbot y)
      change L (x, b) ≤ L (_, b) at h1
      change R (_, b) ≤ R (y, b) at h2
      rw [hLR] at h1
      rw [e] at h1
      refine ⟨(hL b).injective ?_, (hR b).injective (le_antisymm h1 h2)⟩
      show L (x, b) = L (_, b)
      rw [hLR, e]
      exact le_antisymm h1 h2
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hsurj : ∀ b (z : Seg), ∃ x, L (x, b) = z ∨ R (x, b) = z := fun b z => by
    rcases le_total (z : ℝ) (L (⟨1, by simp⟩, b)) with hz | hz
    · obtain ⟨x, hx, ex⟩ := intermediate_value_Icc hle
        (f := fun s => (L (projIcc (-1) 1 hle s, b) : ℝ))
        (continuous_subtype_val.comp (L.continuous.comp
          (continuous_projIcc.prodMk continuous_const))).continuousOn
        (show (z : ℝ) ∈ Icc _ _ from ⟨by rw [projIcc_left, hL0]; exact z.2.1,
          by rw [projIcc_right]; exact hz⟩)
      exact ⟨_, Or.inl (Subtype.ext ex)⟩
    · obtain ⟨x, hx, ex⟩ := intermediate_value_Icc hle
        (f := fun s => (R (projIcc (-1) 1 hle s, b) : ℝ))
        (continuous_subtype_val.comp (R.continuous.comp
          (continuous_projIcc.prodMk continuous_const))).continuousOn
        (show (z : ℝ) ∈ Icc _ _ from ⟨by rw [projIcc_left, ← hLR]; exact hz,
          by rw [projIcc_right, hR1]; exact z.2.2⟩)
      exact ⟨_, Or.inr (Subtype.ext ex)⟩
  let src : C((Seg × B) ⊕ (Seg × B), Seg × B) :=
    ⟨Sum.elim (fun p => (L (p.1, r p.2), p.2)) (fun p => (R (p.1, r p.2), p.2)),
      ((L.continuous.comp (continuous_fst.prodMk (r.continuous.comp continuous_snd))).prodMk
        continuous_snd).sumElim
      ((R.continuous.comp (continuous_fst.prodMk (r.continuous.comp continuous_snd))).prodMk
        continuous_snd)⟩
  let tgt : C((Seg × B) ⊕ (Seg × B), Seg) := ⟨Sum.elim L R, L.continuous.sumElim R.continuous⟩
  have hs : Function.Surjective src := fun ⟨z, b⟩ => by
    obtain ⟨x, e | e⟩ := hsurj (r b) z
    exacts [⟨Sum.inl (x, b), Prod.ext e rfl⟩, ⟨Sum.inr (x, b), Prod.ext e rfl⟩]
  have hq : IsQuotientMap src := src.continuous.isClosedMap.isQuotientMap src.continuous hs
  have hf : Function.FactorsThrough tgt src := by
    rintro (⟨x, b⟩ | ⟨x, b⟩) (⟨y, c⟩ | ⟨y, c⟩) e <;>
      obtain ⟨e1, rfl⟩ := Prod.mk.inj (show ((_, _) : Seg × B) = (_, _) from e) <;>
      simp only [tgt, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr]
    · obtain rfl : x = y := (hL (r b)).injective e1
      rfl
    · obtain ⟨rfl, rfl⟩ := hmeet _ _ _ e1
      exact hLR b
    · obtain ⟨rfl, rfl⟩ := hmeet _ _ _ e1.symm
      exact (hLR b).symm
    · obtain rfl : x = y := (hR (r b)).injective e1
      rfl
  have hΦL : ∀ x b, hq.lift tgt hf (L (x, r b), b) = L (x, b) := fun x b =>
    DFunLike.congr_fun (hq.lift_comp tgt hf) (Sum.inl (x, b))
  have hΦR : ∀ x b, hq.lift tgt hf (R (x, r b), b) = R (x, b) := fun x b =>
    DFunLike.congr_fun (hq.lift_comp tgt hf) (Sum.inr (x, b))
  refine ⟨hq.lift tgt hf, hΦL, hΦR, fun b => ⟨fun z z' e => ?_, fun z => ?_⟩, hsurj⟩
  · obtain ⟨x, rfl | rfl⟩ := hsurj (r b) z <;> obtain ⟨y, rfl | rfl⟩ := hsurj (r b) z' <;>
      simp only [hΦL, hΦR] at e
    · rw [(hL b).injective e]
    · obtain ⟨rfl, rfl⟩ := hmeet _ _ _ e
      exact hLR _
    · obtain ⟨rfl, rfl⟩ := hmeet _ _ _ e.symm
      exact (hLR _).symm
    · rw [(hR b).injective e]
  · obtain ⟨x, rfl | rfl⟩ := hsurj b z
    exacts [⟨_, hΦL x b⟩, ⟨_, hΦR x b⟩]

namespace Cobordism

variable {g f : ℕ}

/-- **Isotopic sides do not matter.**  If a homeomorphism carries the ends of `M` to those of `N`
and the side at `Ψ (p, 0)` to that at `p`, for bijections `Ψ (·, t)` of the side which keep the
height, fix both rims and end at the identity, then the cobordisms are equivalent. -/
theorem equivalent_of_sideIsotopy {M N : Cobordism g f} (Ψ : C(sideFaces × I, sideFaces))
    (hbij : ∀ t, Function.Bijective fun p => Ψ (p, t))
    (hz : ∀ (p : sideFaces) t, (Ψ (p, t) : Space) 2 = (p : Space) 2)
    (hrim : ∀ (p : sideFaces) t, |(p : Space) 2| = 1 → Ψ (p, t) = p) (h1 : ∀ p, Ψ (p, 1) = p)
    (F : M.carrier ≃ₜ N.carrier) (ht : ∀ x, F (M.top x) = N.top x)
    (hb : ∀ x, F (M.bottom x) = N.bottom x)
    (hs : ∀ p, F (M.side (Ψ (p, 0))) = N.side p) : M.Equivalent N := by
  obtain ⟨Θ, hΘt, hΘs, hΘb⟩ := exists_map_modelSurface
    (ContinuousMap.curry ⟨fun q : standardSurface g × I => modelTop g f q.1,
      (modelTop g f).continuous.comp continuous_fst⟩)
    (ContinuousMap.curry ((modelSide g f).comp Ψ))
    (ContinuousMap.curry ⟨fun q : standardSurface f × I => modelBottom g f q.1,
      (modelBottom g f).continuous.comp continuous_fst⟩)
    (fun x y e0 e1 e2 => ContinuousMap.ext fun t => by
      show modelTop g f x = modelSide g f (Ψ (y, t))
      rw [hrim y t (by rw [e2, abs_one])]
      exact modelTop_eq_modelSide_iff.2 ⟨e0, e1, e2⟩)
    (fun x y e0 e1 e2 => ContinuousMap.ext fun t => by
      show modelBottom g f x = modelSide g f (Ψ (y, t))
      rw [hrim y t (by rw [e2, abs_neg, abs_one])]
      exact modelBottom_eq_modelSide_iff.2 ⟨e0, e1, e2⟩)
  let Φ : C(modelSurface g f × I, modelSurface g f) := Θ.uncurry
  have hΦt : ∀ x t, Φ (modelTop g f x, t) = modelTop g f x := fun x t =>
    DFunLike.congr_fun (hΘt x) t
  have hΦb : ∀ x t, Φ (modelBottom g f x, t) = modelBottom g f x := fun x t =>
    DFunLike.congr_fun (hΘb x) t
  have hΦs : ∀ y t, Φ (modelSide g f y, t) = modelSide g f (Ψ (y, t)) := fun y t =>
    DFunLike.congr_fun (hΘs y) t
  have hts : ∀ x y t, modelTop g f x = modelSide g f (Ψ (y, t)) →
      modelTop g f x = modelSide g f y := fun x y t e => by
    rwa [hrim y t (by rw [← hz y t, (modelTop_eq_modelSide_iff.1 e).2.2, abs_one])] at e
  have hbs : ∀ x y t, modelBottom g f x = modelSide g f (Ψ (y, t)) →
      modelBottom g f x = modelSide g f y := fun x y t e => by
    rwa [hrim y t (by rw [← hz y t, (modelBottom_eq_modelSide_iff.1 e).2.2, abs_neg, abs_one])] at e
  have hb' : ∀ t, Function.Bijective fun p => Φ (p, t) := by
    refine fun t => ⟨fun p q e => ?_, fun p => ?_⟩
    · replace e : Φ (p, t) = Φ (q, t) := e
      rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        rcases modelSurface_cases' q with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
        simp only [hΦt, hΦs, hΦb] at e
      · exact e
      · exact hts x y t e
      · exact e
      · exact (hts y x t e.symm).symm
      · rw [(hbij t).1 (modelSide_injective e)]
      · exact (hbs y x t e.symm).symm
      · exact e
      · exact hbs x y t e
      · exact e
    · rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨_, hΦt x t⟩
      · obtain ⟨y, hy⟩ := (hbij t).2 x
        exact ⟨_, (hΦs y t).trans (congrArg _ hy)⟩
      · exact ⟨_, hΦb x t⟩
  obtain ⟨H, hH⟩ := M.exists_homeomorph_of_isotopy Φ hb' fun p => by
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact hΦt x 1
    · rw [hΦs, h1]
    · exact hΦb x 1
  refine equivalent_of_homeomorph (H.trans F) fun p => ?_
  show F (H (M.param p)) = _
  rw [hH]
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [hΦt]; exact ht x
  · rw [hΦs]; exact hs x
  · rw [hΦb]; exact hb x

end Cobordism

end FiniteTypeFoundations

end
