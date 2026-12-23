/-
Collars between an object and a subdivision of it.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.PictureBordism
import Canon.Lemmas.DefectTQFT.Gray.Engine.Glue
import Canon.Lemmas.DefectTQFT.PL.FullSubcomplexRefinement
import Canon.Lemmas.SimplicialComplex.LinearImage

/-!
# Collars of subdivisions

When the cylinders on an object and on a subdivision of it are drawn in one drawing, the cylinder
on the object with one of its ends subdivided is a bordism between the subdivision and the object
drawn there.

## Main results

* `DefectTQFT.exists_collar`, `DefectTQFT.exists_collar_out`.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex Prebordism

variable {n : ℕ} {D : DefectData.{u} n} {ι : Type*} [Fintype ι]
  {lab : (ι → ℝ) → Option (Σ i, D.Label i)} {vol : ∀ k, (Fin k → ι → ℝ) → ℝ} {Y : Set (ι → ℝ)}

/-- A level `lo` and the other level `hi` of a cylinder, the level `lo` subdivided: a complex
drawn where the two cylinders are, with both levels as ends of their kinds. -/
theorem exists_subdivided_level {N N' : DefectObj D} {gE : ℕ → ℕ → ℝ}
    (e : N'.complex.Space ≃ N.complex.Space) (he : ∀ x, (e x).1 = evalAt N'.complex gE x)
    {lo hi : ℕ} (hends : lo = 0 ∧ hi = 2 ∨ lo = 2 ∧ hi = 0)
    {ρ σ : N.complex.Space → ι → ℝ} {ρ' : N'.complex.Space → ι → ℝ}
    (hvol : IsVolume Y lab vol) (CN : SpaceChart (Prebordism.prism N.complex) Y lab vol)
    (hin : CN.SitsThrough N.complex (3 * · + lo) ρ) (hout : CN.SitsThrough N.complex (3 * · + hi) σ)
    (CN' : SpaceChart (Prebordism.prism N'.complex) Y lab vol)
    (hin' : CN'.SitsThrough N'.complex (3 * · + lo) ρ') (hρ : ∀ x, ρ' x = ρ (e x))
    {Rlo Rhi : ℕ → StratifiedComplex D.Label 1} {flo fhi : ℕ → ℕ}
    (hlo : ∀ u ∈ N'.complex.vertices, EquivalentRel (N'.complex.link u).faces
      ((Prebordism.prism N'.complex).link (3 * u + lo), (3 * · + lo)) (Rlo u, flo))
    (hhi : ∀ u ∈ N.complex.vertices, EquivalentRel (N.complex.link u).faces
      ((Prebordism.prism N.complex).link (3 * u + hi), (3 * · + hi)) (Rhi u, fhi)) :
    ∃ (R : StratifiedComplex D.Label 0) (f f₂ : ℕ → ℕ) (C : SpaceChart R Y lab vol),
      Set.InjOn f N'.complex.vertices ∧ Set.InjOn f₂ N.complex.vertices ∧
      (∀ s ∈ N'.complex.faces, R.label (s.image f) = N'.complex.label s) ∧
      (∀ s ∈ N.complex.faces, R.label (s.image f₂) = N.complex.label s) ∧
      Disjoint (f '' N'.complex.vertices) (f₂ '' N.complex.vertices) ∧
      (∀ v ∈ R.vertices, v ∉ f '' N'.complex.vertices → v ∉ f₂ '' N.complex.vertices →
        IsModelledAt D.adjacency R v) ∧
      (∀ u ∈ N'.complex.vertices,
        EquivalentRel (N'.complex.link u).faces (R.link (f u), f) (Rlo u, flo)) ∧
      (∀ u ∈ N.complex.vertices,
        EquivalentRel (N.complex.link u).faces (R.link (f₂ u), f₂) (Rhi u, fhi)) ∧
      C.SitsThrough N'.complex f ρ' ∧ C.SitsThrough N.complex f₂ σ := by
  classical
  have hinjlev : ∀ (k : ℕ) (s : Set ℕ), Set.InjOn (fun v => 3 * v + k) s := fun k _ a _ b _ h => by
    simp only at h; omega
  have hlab : ∀ {k : ℕ}, k = 0 ∨ k = 2 → ∀ (M : DefectObj D), ∀ s ∈ M.complex.faces,
      (Prebordism.prism M.complex).label (s.image (3 * · + k)) = M.complex.label s := by
    rintro k (rfl | rfl) M
    exacts [(Prebordism.hasEnds_cylinder M).label_in, (Prebordism.hasEnds_cylinder M).label_out]
  have hlo02 : lo = 0 ∨ lo = 2 := hends.imp And.left And.left
  have hhi02 : hi = 0 ∨ hi = 2 := hends.symm.imp And.right And.right
  have hlev : lo < 3 ∧ hi < 3 ∧ lo ≠ hi ∧ lo ≠ 1 ∧ hi ≠ 1 := by omega
  let Q := Prebordism.prism N.complex
  have hQdef : Q = Prebordism.prism N.complex := rfl
  have hsub : ∀ {K : StratifiedComplex D.Label 1} {s}, s ∈ K.faces → (s : Set ℕ) ⊆ K.vertices :=
    fun hs v hv => mem_vertices_of_mem hs hv
  have hinjE : Function.Injective (evalAt N'.complex gE) := fun x y hxy =>
    e.injective (Subtype.ext (by rw [he, he, hxy]))
  -- the vertices of the subdivision are points of the object
  have hvert : ∀ v ∈ N'.complex.vertices, ∃ x : N'.complex.Space,
      x.1 = Pi.single v 1 ∧ (e x).1 = gE v := fun v hv => by
    refine ⟨⟨(Pi.single v 1 : ℕ → ℝ), mem_points_of_mem_faces (s := {v}) hv
      (fun j => by by_cases h : j = v <;> simp [h])
      (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)⟩, rfl, ?_⟩
    rw [he]
    exact evalAt_single_point gE _ rfl
  let bot : (ℕ → ℝ) → ℕ → ℝ := markPoint (3 * · + lo) N.complex.vertexFinset
  have hbot : ∀ z : N.complex.Space, bot z.1 ∈ Q.points := fun z => by
    show markPoint (3 * · + lo) N.complex.vertexFinset z.1 ∈ Q.points
    rw [← markPoint_support]
    have hz := z.2.2.2.1
    refine markPoint_mem_points ?_ (hinjlev lo _) z.2.1
      (sum_eq_one _ z (Finset.filter_subset _ _) subset_rfl)
    exact (congrArg Option.isSome (hlab hlo02 N _ hz)).trans hz
  have hbot_inj : ∀ {z z' : N.complex.Space}, bot z.1 = bot z'.1 → z = z' := fun {z z'} h => by
    refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ N.complex.vertexFinset
    · have := congrFun h (3 * v + lo)
      simp only [bot] at this
      rwa [markPoint_apply (hinjlev lo _) hv, markPoint_apply (hinjlev lo _) hv] at this
    · rw [z.2.2.1 v hv, z'.2.2.1 v hv]
  -- the subdivided bottom
  let Φ : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    ∑ v ∈ N'.complex.vertexFinset, (LinearMap.proj v).smulRight (bot (gE v))
  have hΦ : ∀ x : N'.complex.Space, Φ x.1 = bot (e x).1 := fun x => by
    funext u
    simp only [Φ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bot, markPoint, he, evalAt, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hΦsingle : ∀ v ∈ N'.complex.vertices, Φ (Pi.single v 1) = bot (gE v) := fun v hv => by
    obtain ⟨x, hx, hex⟩ := hvert v hv
    rw [← hx, hΦ, hex]
  have hΦinj : Set.InjOn Φ N'.complex.realisation.space := by
    rw [space_realisation]
    intro x hx y hy hxy
    rw [hΦ ⟨x, hx⟩, hΦ ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (e.injective (hbot_inj hxy))
  set T := N'.complex.realisation.imageOfInjOn Φ hΦinj with hTdef
  let gM : ℕ → ℕ → ℝ := fun v => bot (gE v)
  have hgMT : ∀ s ∈ N'.complex.faces, s.image gM ∈ T.faces := fun s hs =>
    (Geometry.SimplicialComplex.mem_faces_imageOfInjOn _ _ _).2
      ⟨_, mem_faces_realisation.2 ⟨s, hs, rfl⟩, by
      rw [Finset.image_image]
      exact Finset.image_congr fun v hv => hΦsingle v (hsub hs hv)⟩
  let V : Set (ℕ → ℝ) := {x | ∃ k, k % 3 = lo ∧ x = Pi.single k 1}
  have hV : ∀ {k : ℕ}, (Pi.single k 1 : ℕ → ℝ) ∈ V ↔ k % 3 = lo := fun {k} =>
    ⟨fun ⟨l, hl, e⟩ => single_injective e ▸ hl, fun hk => ⟨k, hk, rfl⟩⟩
  have hbotface : ∀ t ∈ N.complex.faces, t.image (3 * · + lo) ∈ Q.faces := fun t ht =>
    (congrArg Option.isSome (hlab hlo02 N t ht)).trans ht
  have hcoe : ∀ (t : Finset ℕ), (↑(t.image fun k => (Pi.single k 1 : ℕ → ℝ)) : Set (ℕ → ℝ)) ⊆ V ↔
      ∀ k ∈ t, k % 3 = lo := fun t => by
    simp only [Finset.coe_image, Set.image_subset_iff]
    exact ⟨fun h k hk => hV.1 (h hk), fun h k hk => hV.2 (h k hk)⟩
  have href : ∀ τ ∈ T.faces, ∃ s ∈ Q.realisation.faces, (↑s : Set (ℕ → ℝ)) ⊆ V ∧
      convexHull ℝ (τ : Set (ℕ → ℝ)) ⊆ convexHull ℝ (s : Set (ℕ → ℝ)) := fun τ hτ => by
    obtain ⟨σ, hσ, rfl⟩ := (Geometry.SimplicialComplex.mem_faces_imageOfInjOn _ _ _).1 hτ
    obtain ⟨s, hs, rfl⟩ := mem_faces_realisation.1 hσ
    have hk : (0 : ℝ) < (s.card : ℝ)⁻¹ :=
      inv_pos.2 (by exact_mod_cast Finset.card_pos.2 (nonempty_of_mem_faces hs))
    obtain ⟨c, hc⟩ : ∃ c : N'.complex.Space,
        (e c).1 = ∑ v ∈ s, (s.card : ℝ)⁻¹ • gE v := by
      obtain ⟨c, hcs, -⟩ := exists_point_markPoint hs (w := fun _ => (s.card : ℝ)⁻¹)
        (fun _ => hk.le)
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (inv_pos.1 hk).ne'])
      refine ⟨⟨fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0, mem_points_of_mem_faces hs
        (fun v => by split_ifs; exacts [hk.le, le_rfl]) (fun v hv => if_neg hv)
        ((Finset.sum_congr rfl fun v hv => if_pos hv).trans (by
          rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (inv_pos.1 hk).ne']))⟩, ?_⟩
      rw [he, evalAt_eq_sum _ gE _ (subset_vertexFinset hs) (fun v hv => by
        rw [← ne_zero_iff_mem_support] at hv
        by_contra hvs
        exact hv (if_neg hvs))]
      exact Finset.sum_congr rfl fun v hv => by simp [hv]
    have hpts : ∀ v ∈ s, gE v ∈ N.complex.points := fun v hv => by
      obtain ⟨x, -, hx⟩ := hvert v (hsub hs hv)
      exact hx ▸ (e x).2
    set t := N.complex.support (e c).1 with ht
    have hst : ∀ v ∈ s, N.complex.support (gE v) ⊆ t := fun v hv => by
      rw [ht, hc, support_sum_smul (fun _ _ => hk) hpts]
      exact Finset.subset_biUnion_of_mem (fun v => N.complex.support (gE v)) hv
    refine ⟨(t.image (3 * · + lo)).image fun k => (Pi.single k 1 : ℕ → ℝ),
      mem_faces_realisation.2 ⟨_, hbotface t (e c).2.2.2.1, rfl⟩, (hcoe _).2 fun k hk' => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hk'
        omega, convexHull_min ?_ (convex_convexHull ℝ _)⟩
    intro y hy
    simp only [Finset.coe_image, Set.mem_image, exists_exists_and_eq_and] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    rw [hΦsingle v (hsub hs hv)]
    refine mem_convexHull_single.2 ⟨fun p => Finset.sum_nonneg fun u _ => (hpts v hv).1 u,
      fun p hp => Finset.sum_eq_zero fun u hu => by_contra fun h0 => hp ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨u, hst v hv (mem_support.2 ⟨(Finset.mem_filter.1 hu).1, h0⟩),
        (Finset.mem_filter.1 hu).2⟩
    · rw [Finset.sum_image (hinjlev lo _)]
      have htV : t ⊆ N.complex.vertexFinset := Finset.filter_subset _ _
      rw [Finset.sum_congr rfl fun u hu => markPoint_apply (hinjlev lo _) (htV hu) (w := gE v)]
      exact sum_eq_one N.complex ⟨_, hpts v hv⟩ htV (hst v hv)
  obtain ⟨K', hK', hK'fin, hK'sp⟩ := Q.realisation.exists_fill T (finite_faces_realisation _)
    (Geometry.SimplicialComplex.finite_faces_imageOfInjOn _ _ _ (finite_faces_realisation _)) V
    (fun x ⟨σ, hσ, hσV, hx⟩ => by
      obtain ⟨t, ht, rfl⟩ := mem_faces_realisation.1 hσ
      obtain ⟨hx0, hxt, hx1⟩ := mem_convexHull_single.1 hx
      have hk := (hcoe t).1 hσV
      rw [hTdef, Geometry.SimplicialComplex.space_imageOfInjOn, space_realisation]
      -- the projection to the object
      let t' := t.image (· / 3)
      have ht' : t'.image (3 * · + lo) = t := by
        rw [Finset.image_image]
        exact (Finset.image_congr fun k hkt => show 3 * (k / 3) + lo = id k by
          have := hk k hkt; simp only [id]; omega).trans Finset.image_id
      have hQt : t' ∈ N.complex.faces := by
        have := ht
        simp only [hQdef, mem_faces, Prebordism.prism, Prebordism.prismLabel] at this
        split_ifs at this with h
        · exact this
        · simp at this
      obtain ⟨z, -, hz⟩ :=
        exists_point_markPoint hQt (w := fun v => x (3 * v + lo)) (fun v => hx0 _)
        ((Finset.sum_image (f := x) (hinjlev lo _)).symm.trans (by rw [ht']; exact hx1))
      refine ⟨(e.symm z).1, (e.symm z).2, ?_⟩
      rw [hΦ, e.apply_symm_apply]
      show markPoint (3 * · + lo) N.complex.vertexFinset z.1 = x
      rw [hz]
      funext p
      rw [markPoint]
      by_cases hp : p ∈ t
      · rw [← ht'] at hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
        rw [Finset.sum_filter, Finset.sum_eq_single_of_mem v hv fun b _ hb =>
          if_neg fun e => hb (by omega), if_pos rfl]
      · rw [hxt p hp, Finset.sum_eq_zero fun v hv => absurd (ht' ▸ Finset.mem_image.2
          ⟨v, (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩) hp])
    href
  obtain ⟨R, g, E, hgR, hRf, hRon, hE⟩ :=
    exists_iso_of_triangulation Q K' hK'fin (hK'sp.trans (space_realisation _))
  obtain ⟨C, hC⟩ := SpaceChart.exists_comp_iso CN E hvol
  -- the incoming end
  have hsingle3 : ∀ k, Q.vertices k → (Pi.single k 1 : ℕ → ℝ) ∈ Q.points := fun k hk =>
    mem_points_of_mem_faces (s := {k}) hk (fun j => by by_cases h : j = k <;> simp [h])
      (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)
  have hfill : ∀ s ∈ N'.complex.faces, s.image gM ∈ K'.faces := fun s hs => by
    rw [hK']
    obtain ⟨σ, hσ, hσV, hτσ⟩ := href _ (hgMT s hs)
    refine ⟨Finset.image_nonempty.2 (nonempty_of_mem_faces hs), _, ∅, σ,
      (Finset.union_empty _).symm, .inr (hgMT s hs), hσ, Finset.empty_subset _, by simp, ?_⟩
    rwa [Finset.filter_true_of_mem fun v hv => hσV (Finset.mem_coe.2 hv)]
  have hgM : Set.InjOn gM N'.complex.vertices := fun a ha b hb hab => by
    obtain ⟨x, hx, hxe⟩ := hvert a ha
    obtain ⟨y, hy, hye⟩ := hvert b hb
    have := e.injective (hbot_inj (z := e x) (z' := e y) (by rw [hxe, hye]; exact hab))
    exact single_injective (hx.symm.trans ((congrArg Subtype.val this).trans hy))
  obtain ⟨f, hf, hgf, hfR, hplace⟩ :=
    exists_marking hgR hgM fun s hs => hRon _ (hfill s hs)
  have hsit : C.SitsThrough N'.complex f ρ' := fun x y hy => by
    rw [hC, hρ]
    refine hin (e x) _ ?_
    show (E.toHomeomorph y).1 = bot (e x).1
    rw [hE, hplace x y hy, ← hΦ, show Φ x.1 = evalAt N'.complex gM x from ?_]
    simp only [Φ, evalAt, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    exact rfl
  -- the outgoing end
  let gN : ℕ → ℕ → ℝ := fun u => Pi.single (3 * u + hi) 1
  have htop : ∀ t ∈ N.complex.faces, t.image (3 * · + hi) ∈ Q.faces := fun t ht =>
    (congrArg Option.isSome (hlab hhi02 N t ht)).trans ht
  have hfillN : ∀ t ∈ N.complex.faces, t.image gN ∈ K'.faces := fun t ht => by
    rw [hK']
    refine ⟨Finset.image_nonempty.2 (nonempty_of_mem_faces ht), ∅, _, t.image gN,
      (Finset.empty_union _).symm, .inl rfl, mem_faces_realisation.2 ⟨_, htop t ht, ?_⟩,
      subset_rfl, fun v hv => ?_, by simp⟩
    · rw [Finset.image_image]
      rfl
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
      rw [hV]
      omega
  have hgN : Set.InjOn gN N.complex.vertices := fun a _ b _ hab => by
    have := single_injective hab
    omega
  obtain ⟨f₂, hf₂, hgf₂, hf₂R, hplace₂⟩ :=
    exists_marking hgR hgN fun t ht => hRon _ (hfillN t ht)
  have hsit₂ : C.SitsThrough N.complex f₂ σ := fun x y hy => by
    rw [hC]
    refine hout x _ ?_
    show (E.toHomeomorph y).1 = markPoint (3 * · + hi) N.complex.vertexFinset x.1
    rw [hE, hplace₂ x y hy]
    funext p
    simp only [gN, evalAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, markPoint,
      Finset.sum_filter, Pi.single_apply, mul_ite, mul_one, mul_zero]
    exact Finset.sum_congr rfl fun v _ => if_congr eq_comm rfl rfl
  obtain ⟨hl, hc⟩ := C.end_of_marking hf hfR hsit CN' (hinjlev lo _)
    (hlab hlo02 N') hin' (fun _ => Eventually.of_forall fun _ => Iff.rfl)
    hlo
  obtain ⟨hl₂, hc₂⟩ := C.end_of_marking hf₂ hf₂R hsit₂ CN (hinjlev hi _)
    (hlab hhi02 N) hout (fun _ => Eventually.of_forall fun _ => Iff.rfl)
    hhi
  refine ⟨R, f, f₂, C, hf, hf₂, hl, hl₂, ?_, ?_, hc, hc₂, hsit, hsit₂⟩
  · refine Set.disjoint_left.2 fun i ⟨a, ha, hai⟩ ⟨b, hb, hbi⟩ => ?_
    have he' : gM a = gN b := by rw [← hgf a ha, ← hgf₂ b hb, hai, hbi]
    obtain ⟨x, -, hx⟩ := hvert a ha
    have := congrFun he' (3 * b + hi)
    simp only [gM, gN, bot, markPoint, Pi.single_eq_same] at this
    rw [Finset.sum_eq_zero fun u hu => absurd (Finset.mem_filter.1 hu).2 (by omega)] at this
    exact zero_ne_one this
  · intro v hv hv₁ hv₂
    have hgv : ({g v} : Finset (ℕ → ℝ)) ∈ K'.faces := by simpa using hRf {v} hv
    rw [hK'] at hgv
    obtain ⟨-, τ, r, σ, hτr, hτ, hσ, hrσ, hrV, -⟩ := hgv
    rcases Finset.mem_union.1 (hτr ▸ Finset.mem_singleton_self (g v)) with hgτ | hgr
    · rcases hτ with rfl | hτ
      · simp at hgτ
      obtain ⟨_, hσ', rfl⟩ := (Geometry.SimplicialComplex.mem_faces_imageOfInjOn _ _ _).1 hτ
      obtain ⟨s, hs, rfl⟩ := mem_faces_realisation.1 hσ'
      obtain ⟨_, hy, hyv⟩ := Finset.mem_image.1 hgτ
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      have hav := hsub hs ha
      have hfa : f a ∈ R.vertices :=
        mem_vertices_of_mem (hfR _ hs) (Finset.mem_image_of_mem f ha)
      exact absurd ⟨a, hav, hgR hfa hv ((hgf a hav).trans
        ((hΦsingle a hav).symm.trans hyv))⟩ hv₁
    · obtain ⟨q, hq, rfl⟩ := mem_faces_realisation.1 hσ
      obtain ⟨k, hk, hkv⟩ := Finset.mem_image.1 (hrσ hgr)
      have hk0 : k % 3 ≠ lo := fun h0 => hrV _ hgr (hkv ▸ hV.2 h0)
      have hkQ : k ∈ Q.vertices := mem_vertices_of_mem hq hk
      have hkN : k / 3 ∈ N.complex.vertices := mem_vertices_prism.1 hkQ
      by_cases hk2 : k % 3 = hi
      · have hfk : f₂ (k / 3) ∈ R.vertices :=
          mem_vertices_of_mem (hf₂R _ hkN)
            (Finset.mem_image_of_mem f₂ (Finset.mem_singleton_self _))
        refine absurd ⟨_, hkN, hgR hfk hv ((hgf₂ _ hkN).trans ?_)⟩ hv₂
        rw [← hkv]
        simp only [gN, show 3 * (k / 3) + hi = k by omega]
      · obtain ⟨pv, hpv⟩ : ∃ x : R.Space, x.1 = (Pi.single v 1 : ℕ → ℝ) :=
          ⟨⟨(Pi.single v 1 : ℕ → ℝ), mem_points_of_mem_faces (s := {v}) hv
            (fun j => by by_cases h : j = v <;> simp [h])
            (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)⟩, rfl⟩
        have hqw : E.toHomeomorph pv = (⟨_, hsingle3 k hkQ⟩ : Q.Space) :=
          Subtype.ext ((hE pv).trans ((evalAt_single_point g pv hpv).trans hkv.symm))
        refine C.isModelledAt_of_chart CN pv hpv (⟨_, hsingle3 k hkQ⟩ : Q.Space) rfl ?_
          (Eventually.of_forall fun _ => Iff.rfl) (.refl _) ?_
        · exact congrArg Subtype.val ((hC pv).trans (congrArg CN.toHomeomorph hqw))
        · obtain ⟨u, rfl⟩ : ∃ u, k = 3 * u + 1 := ⟨k / 3, by omega⟩
          exact isModelledAt_cylinder N (by rwa [show (3 * u + 1) / 3 = u by omega] at hkN)

/-- The cylinder on an object with the incoming end subdivided, drawn where the two cylinders
are. -/
theorem exists_collar {N N' : DefectObj D} {gE : ℕ → ℕ → ℝ}
    (e : N'.complex.Space ≃ N.complex.Space) (he : ∀ x, (e x).1 = evalAt N'.complex gE x)
    {ρ σ : N.complex.Space → ι → ℝ} {ρ' σ' : N'.complex.Space → ι → ℝ}
    (hvol : IsVolume Y lab vol) (h : (Prebordism.cylinder N).IsDrawn Y lab vol ρ σ)
    (h' : (Prebordism.cylinder N').IsDrawn Y lab vol ρ' σ') (hρ : ∀ x, ρ' x = ρ (e x)) :
    ∃ W : DefectBordism N' N, W.toPrebordism.IsDrawn Y lab vol ρ' σ := by
  obtain ⟨CN, hin, hout⟩ := h
  obtain ⟨CN', hin', -⟩ := h'
  obtain ⟨R, f, f₂, C, hf, hf₂, hl, hl₂, hd, hm, hc, hc₂, hsit, hsit₂⟩ :=
    exists_subdivided_level e he (.inl ⟨rfl, rfl⟩) hvol CN hin hout CN' hin' hρ
      (fun u hu => cone_in_cylinder N' hu) fun u hu => cone_out_cylinder N hu
  exact ⟨⟨R, f, f₂, hf, hf₂, hl, hl₂, hd, hm, hc, hc₂⟩, C, hsit, hsit₂⟩

/-- The cylinder on an object with the outgoing end subdivided, drawn where the two cylinders
are. -/
theorem exists_collar_out {N N' : DefectObj D} {gE : ℕ → ℕ → ℝ}
    (e : N'.complex.Space ≃ N.complex.Space) (he : ∀ x, (e x).1 = evalAt N'.complex gE x)
    {ρ σ : N.complex.Space → ι → ℝ} {ρ' σ' : N'.complex.Space → ι → ℝ}
    (hvol : IsVolume Y lab vol) (h : (Prebordism.cylinder N).IsDrawn Y lab vol ρ σ)
    (h' : (Prebordism.cylinder N').IsDrawn Y lab vol ρ' σ') (hσ : ∀ x, σ' x = σ (e x)) :
    ∃ W : DefectBordism N N', W.toPrebordism.IsDrawn Y lab vol ρ σ' := by
  obtain ⟨CN, hin, hout⟩ := h
  obtain ⟨CN', -, hout'⟩ := h'
  obtain ⟨R, f, f₂, C, hf, hf₂, hl, hl₂, hd, hm, hc, hc₂, hsit, hsit₂⟩ :=
    exists_subdivided_level e he (.inr ⟨rfl, rfl⟩) hvol CN hout hin CN' hout' hσ
      (fun u hu => cone_out_cylinder N' hu) fun u hu => cone_in_cylinder N hu
  exact ⟨⟨R, f₂, f, hf₂, hf, hl₂, hl, hd.symm, fun v hv h₂ h₁ => hm v hv h₁ h₂, hc₂, hc⟩, C,
    hsit₂, hsit⟩

end DefectTQFT

end
