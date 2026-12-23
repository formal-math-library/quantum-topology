import Canon.CobordismSingularities.Proofs.Excision.ConeFrames
import Canon.CobordismSingularities.Proofs.Excision.DecodeGraph
import Canon.Lemmas.CobordismSingularities.Coordinates
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# The collars of the graphs of a family of configurations

A vector over a point of a cone is the image of a vector of the link under a linear map which
depends on the frame of the deeper stratum.  So exact collars of the members say that the graphs
are products with the cones on the links, below a width continuous in times and parameters.

## Main definitions

* `CobordismSingularities.Excision.coneMap hi f`: the vectors over cones as images of those of
  the links.

## Main results

* `CobordismSingularities.Excision.exists_width_familyGraph`: the collars of the graphs.
-/

open Bundle Set Filter HigherBord
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}

/-- Moving sequences commutes with scalars. -/
theorem linkEmb_smul {k i : ℕ} (h : i ≤ k) (b : ℝ) (v : ℕ → ℝ) :
    linkEmb k i (b • v) = b • linkEmb k i v := by
  funext p
  by_cases hp : ∃ q, linkCoord k i q = p
  · obtain ⟨q, rfl⟩ := hp
    simp only [Pi.smul_apply, linkEmb_apply_linkCoord h]
  · simp only [Pi.smul_apply, linkEmb_eq_zero fun q hq ↦ hp ⟨q, hq⟩, smul_zero]

/-- The vector over a cone given by a vector of a link: its time in the direction `i` is radial,
its later times combine the frame `f`. -/
def coneMap {i : Fin k} (hi : (i : ℕ) < n) (f : Fin n → Canon.Bordism.Ambient n) :
    Canon.Bordism.Ambient n →ₗ[ℝ] Canon.Bordism.Ambient n where
  toFun e := (Pi.single (radialCoord k i) (e.2 ⟨i, hi⟩) + linkEmb k i e.1, 0) +
    ∑ q : Fin (n - ((i : ℕ) + 1)), e.2 ⟨(i : ℕ) + 1 + q, by omega⟩ • f (q.castLE (Nat.sub_le _ _))
  map_add' e e' := by
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, linkEmb_add i.isLt.le, Pi.single_add,
      add_smul, Finset.sum_add_distrib]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  map_smul' b e := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, linkEmb_smul i.isLt.le, smul_eq_mul,
      mul_smul, ← Finset.smul_sum, RingHom.id_apply, smul_add, Prod.smul_mk, smul_zero]
    rw [← Pi.single_smul']
    rfl

/-- The vector over a cone in terms of the components read by the framing of a link. -/
theorem coneMap_eq {i : Fin k} (hi : (i : ℕ) < n) (f : Fin n → Canon.Bordism.Ambient n)
    {e : Canon.Bordism.Ambient n} {b : ℝ} {w : EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1)))}
    (he : e.2 = linkDirection n i b w) :
    coneMap hi f e = (Pi.single (radialCoord k i) b + linkEmb k i e.1 +
        ∑ q, w q • (f (q.castLE (Nat.sub_le _ _))).1,
      ∑ q, w q • (f (q.castLE (Nat.sub_le _ _))).2) := by
  have hb : e.2 ⟨i, hi⟩ = b := by simp [he, linkDirection]
  have hw : ∀ q : Fin (n - ((i : ℕ) + 1)), e.2 ⟨(i : ℕ) + 1 + q, by omega⟩ = w q := fun q ↦ by
    rw [he, linkDirection, dif_pos (show (i : ℕ) < (i : ℕ) + 1 + q by omega)]
    exact congrArg w (Fin.ext (Nat.add_sub_cancel_left _ _))
  simp only [coneMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hb, Finset.sum_congr rfl fun q _ ↦ by rw [hw q]]
  exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

variable {i : Fin k} {j : Fin ((i : ℕ) + 1)} {x : X.Label i.succ}

/-- Cone vectors are the images of the vectors of the links. -/
theorem isConeVector_iff (hi : (i : ℕ) < n) (hlink : X.IsLink i x) {xE : TotalInf n 0}
    {f : Fin n → Canon.Bordism.Ambient n} {d : Fin (n - (j : ℕ))}
    {e : Canon.Bordism.Ambient n} :
    IsConeVector X i x j xE f d e ↔ ∃ zE ∈ X.link i x j, zE.1.1 = xE ∧
      zE.2.snd = EuclideanSpace.single d (1 : ℝ) ∧ e = coneMap hi f zE.1.2 := by
  refine exists_congr fun zE ↦ and_congr_right fun hzE ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨b, w, h₁, h₂⟩ ↦ h₂.trans (coneMap_eq hi f h₁).symm, fun h ↦ ?_⟩
  obtain ⟨b, w, hbw⟩ := exists_linkDirection hi zE.1.2.2
    fun d hd ↦ ((hlink.2 j zE hzE).1 d hd).2
  exact ⟨b, w, hbw, h.trans (coneMap_eq hi f hbw)⟩

/-- Over a point of a link its vectors are the combinations of those of a frame, with one
label. -/
theorem exists_linkFrame (hlink : X.IsLink i x)
    {zE : StratumGraph n j (X.Label (j.castLE (Nat.succ_le_succ i.isLt.le))) 0}
    (hzE : zE ∈ X.link i x j) :
    ∃ vE : WithDiscreteTopology (X.Label (j.castLE (Nat.succ_le_succ i.isLt.le))) ×
        (Fin n → Canon.Bordism.Ambient n),
      ∀ e b, ((zE.1.1, e), b) ∈ X.link i x j ↔ b.proj = vE.1 ∧
        e = ∑ d : Fin (n - (j : ℕ)), b.snd d • vE.2 (d.castLE (Nat.sub_le _ _)) := by
  obtain ⟨r, σ, -, hσ⟩ := hlink.1.1 j
  obtain ⟨vE, hvE⟩ := exists_isFrameAt (hσ 0).2.1 (hσ 0).2.2 hzE
  refine ⟨vE, fun e b ↦ (hvE.mem_iff (hσ 0).2.2 e b).trans
    (and_congr_right fun _ ↦ Eq.congr_right ?_)⟩
  exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

/-- A combination of a standard basis vector. -/
theorem sum_single_smul {d : ℕ} (g : Fin d → Canon.Bordism.Ambient n) (a : Fin d) :
    ∑ q, (EuclideanSpace.single a (1 : ℝ)) q • g q = g a := by
  simp [PiLp.single_apply]

variable {v : ExtSimplex l → ConfigMember X m K} {q : StablePBordTuple n n m K l}

/-- **The collars of the graphs.**  Below a continuous positive width in the radial coordinate the
graph of the stratum `j` is the product of that of the stratum `i + 1` with the cones on the
links. -/
theorem exists_width_familyGraph (hk : k ≤ n) (hlink : ∀ i x, X.IsLink i x)
    (hv : IsConfigFamily v) (hq : q.toFamily.member = fun s ↦ (v s).base) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily q.1.1) ∧
      (∀ p ∈ boxFamily q.1.1, 0 < ε p) ∧
      ∀ z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l,
        z.1.1.1 (radialCoord k i) < ε z.1.1.2 →
          (z ∈ familyGraph v (j.castLE (Nat.succ_le_succ i.isLt.le)) β ↔
            z ∈ X.coneGraph i j (familyGraph v i.succ β)) := by
  have hbox : ∀ p : (Fin n → ℝ) × ExtSimplex l,
      p.1 ∈ timeBox (v p.2).base ↔ p ∈ boxFamily q.1.1 := fun p ↦ by
    rw [← show q.toFamily.member p.2 = (v p.2).base from congrFun hq p.2]
    exact Iff.rfl
  let good : boxFamily q.1.1 → Set ℝ := fun p ↦ {c | 0 < c ∧ IsCollarAt (v p.1.2) β i p.1.1 c}
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const (t := good)
    (fun p ↦ convex_iff_ordConnected.2 ⟨fun a ha b hb c hc ↦
      ⟨ha.1.trans_le hc.1, hb.2.mono hc.2⟩⟩)
    fun p ↦ by
      obtain ⟨c, hc, hev⟩ := hv.collar β i p.1 ((hbox p.1).2 p.2)
      exact ⟨c, ((continuous_subtype_val.tendsto p).eventually hev).mono fun _ h ↦ ⟨hc, h⟩⟩
  classical
  let ε : (Fin n → ℝ) × ExtSimplex l → ℝ := fun p ↦
    if h : p ∈ boxFamily q.1.1 then g ⟨p, h⟩ else 0
  have hε : ∀ p : boxFamily q.1.1, ε p = g p := fun p ↦ dif_pos p.2
  refine ⟨ε, continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr fun p ↦ (hε p).symm),
    fun p hp ↦ (hε ⟨p, hp⟩) ▸ (hg _).1, fun z hz ↦ ?_⟩
  obtain ⟨⟨⟨⟨y, t, s⟩, vec⟩, ⟨b₀, c⟩⟩, rfl⟩ :
      ∃ z' : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l, z' = z := ⟨z, rfl⟩
  have hcollar : (t, s) ∈ boxFamily q.1.1 → IsCollarAt (v s) β i t (ε (t, s)) := fun h ↦
    hε ⟨(t, s), h⟩ ▸ (hg ⟨(t, s), h⟩).2
  have hin : ∀ {y' : ℕ → ℝ} {u : ConfigValue X}, ((y', t), u) ∈ memberStrata (v s) β →
      (t, s) ∈ boxFamily q.1.1 := fun hu ↦
    mem_boxFamily_of_mem_part hq (((hv.member s).mem_memberStrata_iff hk).1 hu).2.1
  have hi : (i : ℕ) < n := i.isLt.trans_le hk
  constructor
  · rintro ⟨u, hu, hlab, hvec⟩
    have hju : codim u = (j : ℕ) :=
      congrArg (fun s : Σ j, X.Label j ↦ (s.1 : ℕ)) hlab
    obtain ⟨zS, hS, x, hx, j', zE, hE, a, ha, h1, h2, h3⟩ :=
      (hcollar (hin hu) ((y, t), u) rfl (hju.le.trans (Nat.lt_succ_iff.1 j.2)) hz).1 hu
    obtain rfl : j' = j := Fin.ext
      ((congrArg (fun s : Σ j, X.Label j ↦ (s.1 : ℕ)) (h2.symm.trans hlab)) :)
    obtain ⟨vE, hvE⟩ := exists_linkFrame (hlink i x) hE
    have hlabE : vE.1 = b₀ := ((hvE zE.1.2 zE.2).1 hE).1.symm.trans
      (congrArg (WithTopology.toTopology ⊥)
        (eq_of_heq (Sigma.mk.inj_iff.1 (h2.symm.trans hlab)).2))
    have hu2 : ∀ d : Fin (n - (j' : ℕ)), u.2 (d.castLE (Nat.sub_le _ _)) =
        coneMap hi zS.2.2 (vE.2 (d.castLE (Nat.sub_le _ _))) := fun d ↦ by
      have h := h3 (d.castLE (Nat.sub_le _ _))
      rw [dif_pos (show ((d.castLE (Nat.sub_le _ _) : Fin n) : ℕ) < n - (j' : ℕ) from d.2)] at h
      obtain ⟨zd, hzd, hzdx, hzds, he⟩ := (isConeVector_iff hi (hlink i x)).1 h
      rw [he]
      have hmem : ((zE.1.1, zd.1.2), zd.2) ∈ X.link i x j' := by
        rw [← hzdx]
        exact hzd
      rw [((hvE _ _).1 hmem).2, hzds]
      exact congrArg _ (sum_single_smul _ d)
    let vecE := ∑ d : Fin (n - (j' : ℕ)), c d • vE.2 (d.castLE (Nat.sub_le _ _))
    have hzE : ((zE.1.1, vecE), ⟨b₀, c⟩) ∈ X.link i x j' :=
      (hvE _ _).2 ⟨hlabE.symm, rfl⟩
    obtain ⟨b, w, hbw⟩ := exists_linkDirection hi vecE.2
      fun d hd ↦ (((hlink i x).2 j' _ hzE).1 d hd).2
    refine ⟨(((zS.1.1, t, s), frameMap (i.succ : ℕ) zS.2 w),
      ⟨WithTopology.toTopology ⊥ x, w⟩), ⟨zS.2, ?_, hx, rfl⟩,
      ((zE.1.1, vecE), ⟨b₀, c⟩), hzE, a, b, ha,
      Prod.ext (congrArg Prod.fst h1 :) rfl, ?_, hbw, rfl⟩
    · show ((zS.1.1, t), zS.2) ∈ memberStrata (v s) β
      rw [show t = zS.1.2 from congrArg Prod.snd h1]
      exact hS
    · refine hvec.trans ?_
      have hlin : frameMap j' u c = coneMap hi zS.2.2 vecE := by
        simp only [vecE, frameMap_apply, map_sum, map_smul]
        exact Finset.sum_congr rfl fun d _ ↦ by rw [hu2 d]
      refine hlin.trans ((coneMap_eq hi _ hbw).trans ?_)
      rw [frameMap_apply]
      exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  · rintro ⟨zS, ⟨uS, hS, hlS, hvecS⟩, zE, hE, a, b, ha, h1, h2, hdir, h4⟩
    obtain ⟨⟨⟨yS, tS, sS⟩, vecS⟩, ⟨xS, cS⟩⟩ := zS
    obtain ⟨h1a, h1b⟩ := Prod.ext_iff.1 h1
    obtain rfl : t = tS := congrArg Prod.fst h1b
    obtain rfl : s = sS := congrArg Prod.snd h1b
    obtain ⟨vE, hvE⟩ := exists_linkFrame (hlink i _) hE
    let jc := j.castLE (Nat.succ_le_succ i.isLt.le)
    let u : ConfigValue X := (WithTopology.toTopology ⊥ ⟨jc, b₀.ofTopology⟩, fun d ↦
      if (d : ℕ) < n - (j : ℕ) then coneMap hi uS.2 (vE.2 d) else 0)
    have hb₀ : b₀ = vE.1 := (congrArg TotalSpace.proj h4).trans ((hvE zE.1.2 zE.2).1 hE).1
    refine ⟨u, ?_, rfl, ?_⟩
    · refine (hcollar (hin hS) ((y, t), u) rfl (Nat.lt_succ_iff.1 j.2) hz).2
        ⟨((yS, t), uS), hS, xS.ofTopology, hlS, j, zE, hE, a, ha, Prod.ext h1a rfl,
          congrArg (fun z ↦ (⟨jc, TotalSpace.proj z |>.ofTopology⟩ : Σ j, X.Label j)) h4,
          fun d ↦ ?_⟩
      by_cases hd : (d : ℕ) < n - (j : ℕ)
      · rw [dif_pos hd]
        refine (isConeVector_iff hi (hlink i _)).2 ⟨((zE.1.1, vE.2 d),
          ⟨vE.1, EuclideanSpace.single (⟨d, hd⟩ : Fin (n - (j : ℕ))) (1 : ℝ)⟩),
          (hvE _ _).2 ⟨rfl, ?_⟩, rfl, rfl, if_pos hd⟩
        exact (sum_single_smul (fun q : Fin (n - (j : ℕ)) ↦
          vE.2 (q.castLE (Nat.sub_le _ _))) ⟨d, hd⟩).symm
      · rw [dif_neg hd]
        exact if_neg hd
    · have hE2 := ((hvE zE.1.2 zE.2).1 hE).2
      refine h2.trans (Eq.trans (Eq.trans ?_ (congrArg (coneMap hi uS.2) hE2)) ?_)
      · rw [coneMap_eq hi uS.2 hdir, show vecS = frameMap (i.succ : ℕ) uS cS from hvecS,
          frameMap_apply]
        exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
      · rw [frameMap_apply]
        simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← show c = zE.2.snd from congrArg TotalSpace.snd h4]
        exact congrArg _ (if_pos d.2).symm

end CobordismSingularities.Excision
