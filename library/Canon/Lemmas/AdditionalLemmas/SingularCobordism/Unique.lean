/-
Maps of singular bundle data are determined off the link.
-/
import Canon.Lemmas.InstantonFloer.ClutchingLoop
import Canon.Lemmas.InstantonFloer.DoubledCharts
import Canon.Lemmas.InstantonFloer.DoubledPoints
import Canon.Lemmas.InstantonFloer.PlaneSurface
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Canon.Lemmas.Topology.TwoPointFibres

/-!
# Maps of singular bundle data are determined off the link

An equivariant map from the bundle of singular bundle data to an `SO(3)` bundle on another doubled
space that lies over a map of the underlying spaces is determined by its values off the link.  In
particular the two sheets over the link cannot be exchanged while the map is kept off the link: near
the link the frames over the two sheets differ by the clutching, which has no limit.

* `AdditionalLemmas.SingularCobordism.eq_of_eqOn_compl`: the statement.
* `AdditionalLemmas.SingularCobordism.exists_sheet`: such a map carries the points over the double cover
  to points over the other double cover, by a continuous map of the double covers.
-/

open Set Topology MulOpposite InstantonFloer

universe u

noncomputable section

namespace AdditionalLemmas.SingularCobordism

/-- Group elements that carry one continuous family of points of a principal bundle to another are a
continuous family. -/
theorem continuous_of_smul_eq {G B T : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] [TopologicalSpace T] (Q : PrincipalBundle.{u} G B) {a b : T → Q.E}
    (ha : Continuous a) (hb : Continuous b) {g : T → G} (h : ∀ t, op (g t) • a t = b t) :
    Continuous g := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨e, he, hs⟩ := Q.exists_trivialization (Q.proj (a t))
  have h1 : ∀ x, Q.proj x ∈ e.baseSet → ContinuousAt (fun y => (e y).2) x := fun x hx =>
    continuous_snd.continuousAt.comp (e.toOpenPartialHomeomorph.continuousAt (e.mem_source.2 hx))
  have h2 : Q.proj (b t) ∈ e.baseSet := by
    rw [← h, Q.proj_smul]
    exact he
  refine ((ContinuousAt.comp (f := a) (h1 _ he) ha.continuousAt).inv.mul
    (ContinuousAt.comp (f := b) (h1 _ h2) hb.continuousAt)).congr ?_
  filter_upwards [(e.open_source.preimage ha).mem_nhds (e.mem_source.2 he)] with s hm
  change (e (a s)).2⁻¹ * (e (b s)).2 = g s
  rw [← h s, hs _ hm, inv_mul_cancel_left]

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {S : Set X} {p : E → S}

/-- At most two points of a doubled space lie over a point. -/
theorem eq_of_ne_of_proj_eq (hp : IsDoubleCover p) {a b c : NonHausdorffDouble S p} (hb : b ≠ a)
    (hc : c ≠ a) (hba : b.proj = a.proj) (hca : c.proj = a.proj) : b = c := by
  have key : ∀ {d e : NonHausdorffDouble S p}, d.proj = e.proj → d ≠ e →
      ∃ i j, d.toSum = .inr i ∧ e.toSum = .inr j := by
    rintro ⟨x | i, hx⟩ ⟨y | j, hy⟩ h hne
    · exact absurd (NonHausdorffDouble.ext_toSum (congrArg Sum.inl h)) hne
    · exact absurd ((show x = (p j : X) from h) ▸ (p j).2) (hx x rfl)
    · exact absurd ((show (p i : X) = y from h) ▸ (p i).2) (hy y rfl)
    · exact ⟨i, j, rfl, rfl⟩
  obtain ⟨i, k, hi, hk⟩ := key hba hb
  obtain ⟨j, k', hj, hk'⟩ := key hca hc
  obtain rfl : k = k' := Sum.inr_injective (hk.symm.trans hk')
  have h1 : ∀ {d : NonHausdorffDouble S p} {l}, d.toSum = .inr l → d.proj = p l := fun {d l} h => by
    rw [NonHausdorffDouble.proj, h, Sum.elim_inr]
  have h2 : i = j := Set.eq_of_ne_of_ncard_preimage_eq_two (p := p)
    (fun x => (Nat.card_coe_set_eq _).symm.trans (hp.card_fiber x)) (y := k)
    (fun h => hb (NonHausdorffDouble.ext_toSum (hi.trans ((congrArg Sum.inr h).trans hk.symm))))
    (Subtype.ext ((h1 hi).symm.trans (hba.trans (h1 hk))))
    (fun h => hc (NonHausdorffDouble.ext_toSum (hj.trans ((congrArg Sum.inr h).trans hk.symm))))
    (Subtype.ext ((h1 hj).symm.trans (hca.trans (h1 hk))))
  exact NonHausdorffDouble.ext_toSum (hi.trans ((congrArg Sum.inr h2).trans hj.symm))

/-- **An equivariant map of bundles on doubled spaces carries sheets to sheets.**  If it is injective
and lies over a map of spaces that carries the doubled subset to the doubled subset, there is a
continuous injective map of the double covers below it. -/
theorem exists_sheet {X' E' : Type} [TopologicalSpace X'] [TopologicalSpace E'] {S' : Set X'}
    {p' : E' → S'} (hp : IsOpenMap p') (Q : SO3Bundle (NonHausdorffDouble S p))
    (Q' : SO3Bundle (NonHausdorffDouble S' p')) {f : X → X'} (hfS : ∀ x ∈ S, f x ∈ S')
    {Ψ : Q.E → Q'.E} (hc : Continuous Ψ) (hi : Function.Injective Ψ)
    (hf : ∀ r, (Q'.proj (Ψ r)).proj = f (Q.proj r).proj)
    (hs : ∀ (g : SO3) r, Ψ (op g • r) = op g • Ψ r) :
    ∃ d : E → E', Continuous d ∧ Function.Injective d ∧ (∀ e, (p' (d e) : X') = f (p e)) ∧
      ∀ r e, (Q.proj r).toSum = .inr e → (Q'.proj (Ψ r)).toSum = .inr (d e) := by
  let i : E → NonHausdorffDouble S p := SingularInstanton.ofCover p
  choose σ hσ using Q.surjective_proj
  have hd : ∀ e, ∃ e', (Q'.proj (Ψ (σ (i e)))).toSum = .inr e' ∧ (p' e' : X') = f (p e) := by
    intro e
    have h1 : (Q'.proj (Ψ (σ (i e)))).proj = f (p e) := by
      rw [hf, hσ]
      rfl
    rcases h2 : Q'.proj (Ψ (σ (i e))) with ⟨x | e', hx⟩
    · rw [h2] at h1
      exact absurd (hfS _ (p e).2) (hx _ (congrArg Sum.inl h1))
    · rw [h2] at h1
      exact ⟨e', rfl, h1⟩
  choose d hd hdf using hd
  have hb : ∀ r r', Q.proj r = Q.proj r' → Q'.proj (Ψ r) = Q'.proj (Ψ r') := fun r r' h => by
    obtain ⟨g, rfl⟩ := Q.exists_smul_eq h
    rw [hs, Q'.proj_smul]
  have hdr : ∀ r e, (Q.proj r).toSum = .inr e → (Q'.proj (Ψ r)).toSum = .inr (d e) :=
    fun r e h => by
      rw [hb r (σ (i e)) ((NonHausdorffDouble.ext_toSum h).trans (hσ _).symm), hd]
  refine ⟨d, continuous_def.2 fun V hV => ?_, fun e e' h => ?_, hdf, hdr⟩
  · obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.1 (hp V hV)
    have h1 : IsOpen (Q.proj '' ((fun r => Q'.proj (Ψ r)) ⁻¹'
        {q | Sum.elim (· ∈ U) (· ∈ V) q.toSum})) :=
      Q.isOpenMap_proj _ ((SingularInstanton.isOpen_setOf_elim p' hU hV hUV.symm).preimage
        (Q'.continuous_proj.comp hc))
    convert h1.preimage (SingularInstanton.continuous_ofCover p) using 1
    ext e
    constructor
    · intro he
      refine ⟨σ (i e), ?_, hσ _⟩
      change Sum.elim (· ∈ U) (· ∈ V) (Q'.proj (Ψ (σ (i e)))).toSum
      rw [hd]
      exact he
    · rintro ⟨r, hr, hre⟩
      change Sum.elim (· ∈ U) (· ∈ V) (Q'.proj (Ψ r)).toSum at hr
      rwa [hdr r e (congrArg NonHausdorffDouble.toSum hre)] at hr
  · have h1 : Q'.proj (Ψ (σ (i e))) = Q'.proj (Ψ (σ (i e'))) :=
      NonHausdorffDouble.ext_toSum ((hd e).trans ((congrArg Sum.inr h).trans (hd e').symm))
    obtain ⟨g, hg⟩ := Q'.exists_smul_eq h1
    rw [← hs] at hg
    have h2 : i e = i e' := by rw [← hσ (i e), ← hσ (i e'), ← hi hg, Q.proj_smul]
    exact Sum.inr_injective (congrArg NonHausdorffDouble.toSum h2)

variable {Y : Type} [TopologicalSpace Y] {K : Set Y}

/-- **A map of singular bundle data is determined off the link.**  Two maps over the same map of
spaces that agree off the link are equal, if one of them is injective and equivariant.  So one cannot
be made from the other by exchanging the two sheets over the link. -/
theorem eq_of_eqOn_compl (P : SingularBundleData Y K) (hp : IsDoubleCover p)
    (Q : SO3Bundle (NonHausdorffDouble S p)) {f : Y → X} {Ψ Ψ' : P.bundle.E → Q.E}
    (hc : Continuous Ψ) (hc' : Continuous Ψ') (hi : Function.Injective Ψ)
    (hf : ∀ r, (Q.proj (Ψ r)).proj = f (P.bundle.proj r).proj)
    (hf' : ∀ r, (Q.proj (Ψ' r)).proj = f (P.bundle.proj r).proj)
    (hs : ∀ (g : SO3) r, Ψ (op g • r) = op g • Ψ r)
    (h : ∀ r, (P.bundle.proj r).proj ∉ K → Ψ r = Ψ' r) : Ψ = Ψ' := by
  funext r
  by_cases hr : (P.bundle.proj r).proj ∈ K
  swap
  · exact h r hr
  obtain ⟨φ, hφ, hφ0, hφK, s, -, hs0, hsφ, τ, hτ, hpr, he, -, hcl⟩ := P.localForm _ hr
  have hproj : ∀ b q g, (P.bundle.proj (τ b (q, g))).proj = φ q := fun b q g => by
    rw [hpr, proj_sheetChart (hsφ b)]
  have hne : P.bundle.proj (τ true (0, 1)) ≠ P.bundle.proj (τ false (0, 1)) := fun h1 => by
    rw [hpr, hpr] at h1
    have h2 := congrArg NonHausdorffDouble.toSum h1
    rw [sheetChart_toSum_of_eq rfl, sheetChart_toSum_of_eq rfl] at h2
    exact hs0 _ (Sum.inr_injective h2)
  have hcl' : ∀ b q g, q.2 ≠ 0 → τ b (q, g) = τ (!b) (q, clutchingMap q.2 * g) := by
    rintro (_ | _) q g hq
    · exact hcl q g hq
    · rw [Bool.not_true, hcl q _ hq, ← mul_assoc, PlaneSurface.clutchingMap_mul_self, one_mul]
  -- the point `r` lies in one of the two frames
  obtain ⟨b, g, hbg⟩ : ∃ b g, τ b (0, g) = r := by
    have h1 : ∃ b, P.bundle.proj (τ b (0, 1)) = P.bundle.proj r := by
      by_contra! h1
      refine hne (eq_of_ne_of_proj_eq P.isDoubleCover (h1 true) (h1 false) ?_ ?_) <;>
        rw [hproj, hφ0]
    obtain ⟨b, hb⟩ := h1
    obtain ⟨g, hg⟩ := P.bundle.exists_smul_eq hb
    exact ⟨b, g, by rw [← hg, ← he, one_mul]⟩
  -- the value of the second map at `r` lies over the image of one of the two frames
  have hne' : Q.proj (Ψ (τ true (0, 1))) ≠ Q.proj (Ψ (τ false (0, 1))) := fun h1 => by
    obtain ⟨k, hk⟩ := Q.exists_smul_eq h1
    rw [← hs] at hk
    exact hne (by rw [← hi hk, P.bundle.proj_smul])
  obtain ⟨b', hb'⟩ : ∃ b', Q.proj (Ψ (τ b' (0, 1))) = Q.proj (Ψ' r) := by
    by_contra! h1
    refine hne' (eq_of_ne_of_proj_eq hp (h1 true) (h1 false) ?_ ?_) <;>
      rw [hf, hf', hproj, hφ0]
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  have hcont : ∀ b (g : SO3), Continuous fun z : ℂ => τ b (((0 : ℝ), z), g) := fun b g =>
    (hτ b).continuous.comp (by fun_prop)
  -- near the link the second map carries the frame of `r` to multiples of the image of that frame
  obtain ⟨k, hk⟩ := Q.exists_smul_eq hb'
  have key : ∀ c : ℂ → SO3, (∀ z, z ≠ 0 → τ b ((0, z), g) = τ b' ((0, z), c z * g)) →
      Continuous fun z => if z = 0 then k else c z * g := fun c h1 =>
    continuous_of_smul_eq Q (hc.comp (hcont b' 1)) (hc'.comp (hcont b g)) fun z => by
      by_cases hz : z = 0
      · rw [if_pos hz, hz]
        change op k • Ψ (τ b' (0, 1)) = Ψ' (τ b (0, g))
        rw [hk, hbg]
      · change op (if z = 0 then k else c z * g) • Ψ (τ b' ((0, z), 1)) = Ψ' (τ b ((0, z), g))
        rw [if_neg hz, ← h _ (by rwa [hproj, hφK]), h1 z hz, ← hs, ← he, one_mul]
  rcases eq_or_ne b' b with rfl | hb
  · have h1 := (key (fun _ => 1) fun z _ => by rw [one_mul]).ext_on
      (dense_compl_singleton (0 : ℂ)) (continuous_const (y := g)) fun z hz => by
        simp only [if_neg (show z ≠ 0 from hz), one_mul]
    have h2 : k = g := by simpa using congrFun h1 0
    rw [← hk, h2, ← hs, ← he, one_mul, hbg]
  · refine absurd ⟨_, (key clutchingMap fun z hz => ?_).mul (continuous_const (y := g⁻¹)),
      fun z hz => ?_⟩ not_exists_continuous_eq_clutchingMap
    · rw [hcl' b _ g hz, show (!b) = b' by revert hb; cases b <;> cases b' <;> simp]
    · have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz ▸ one_ne_zero)
      change (if z = 0 then k else clutchingMap z * g) * g⁻¹ = clutchingMap z
      rw [if_neg hz0, mul_inv_cancel_right]

end AdditionalLemmas.SingularCobordism
