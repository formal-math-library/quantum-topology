import Canon.Bridge.Proofs.HigherBord.Families.FramedSmooth
import Canon.CobordismSingularities.Datum
import Canon.CobordismSingularities.Proofs.Excision.StratumFrames
import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# Frames over the cones on the links

A frame of a graph determines all its vectors over that point.  Within a collar, having a frame
in the graph of a stratum is the same as being a point of the product with a cone whose vectors
are cone vectors over a frame of the deeper stratum.

## Main results

* `CobordismSingularities.Excision.IsFrameAt.mem_iff`: the vectors over a point with a frame.
* `CobordismSingularities.Excision.eq_of_conePoint_eq`: a point of a cone product is decomposed
  in one way.
* `CobordismSingularities.Excision.isFrameAt_iff_cone`: frames within a collar.
-/

open Bundle Set HigherBord

noncomputable section

namespace CobordismSingularities.Excision

variable {r n j c l m k : ℕ} {L : Type} {K : Fin n → ℕ}
  {σ : PBordSimplex r (n - j) n K l} {G : Set (StratumGraph n j L l)}

/-- Every point of a graph has a frame. -/
theorem exists_isFrameAt (hsym : IsWallSymmetric σ.M c) (hG : IsFramedGraph σ c G)
    {z : StratumGraph n j L l} (hz : z ∈ G) : ∃ v, IsFrameAt G z.1.1 v := by
  obtain ⟨v, -, hv, -⟩ := exists_frames hsym hG
  obtain ⟨x, ⟨hx, hpos⟩, hxz⟩ : z.1.1 ∈ Total.toInf '' {x ∈ σ.M | ∀ p : Fin r, (p : ℕ) < c →
      0 ≤ x.1 p} := graphPoints_eq hG ▸ (mem_image_of_mem _ hz :)
  have he : foldPoint c x = x := Prod.ext (funext fun p ↦ by
    show (if (p : ℕ) < c then |x.1 p| else x.1 p) = x.1 p
    split_ifs with hp
    exacts [abs_of_nonneg (hpos p hp), rfl]) rfl
  refine ⟨v ⟨x, hx⟩, ?_⟩
  have h := hv ⟨x, hx⟩
  rwa [he, hxz] at h

/-- **The vectors over a point with a frame**: one for each image, the combination of the frame. -/
theorem IsFrameAt.mem_iff (hG : IsFramedGraph σ c G) {q : TotalInf n l}
    {v : WithDiscreteTopology L × (Fin n → Canon.Bordism.Ambient n)} (h : IsFrameAt G q v)
    (e : Canon.Bordism.Ambient n) (b : TotalSpace (EuclideanSpace ℝ (Fin (n - j)))
      (Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - j))))) :
    ((q, e), b) ∈ G ↔ b.proj = v.1 ∧
      e = (∑ i : Fin (n - j), b.snd i • (v.2 (i.castLE (Nat.sub_le _ _))).1,
        ∑ i : Fin (n - j), b.snd i • (v.2 (i.castLE (Nat.sub_le _ _))).2) := by
  obtain ⟨F, -, hlin, rfl⟩ := hG
  obtain ⟨⟨_, ⟨p₀, rfl⟩, hq₀, hlab⟩, hd⟩ := h
  let x := p₀.1.1
  have hx : x ∈ σ.M := p₀.2.1.1
  obtain ⟨a, f, hf⟩ := hlin x hx p₀.2.2
  have hv : v.1 = a := hlab.symm.trans (congrArg TotalSpace.proj (hf p₀ rfl))
  let T : verticalSpace σ.M x →ₗ[ℝ] Canon.Bordism.Ambient n :=
    (Canon.Bordism.inclLinear n r).toLinearMap ∘ₗ (verticalSpace σ.M x).subtype
  have hT : ∀ w, T w = (extendZero r w.1.1, w.1.2) := fun w ↦
    show Canon.Bordism.inclLinear n r w.1 = _ from inclLinear_eq w.1
  have hmem : ∀ e b, ((q, e), b) ∈ Set.range (fun q : cornerBundle σ.M c ↦
        ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q)) ↔
      b.proj = a ∧ e = T (f.symm b.snd) := by
    intro e b
    constructor
    · rintro ⟨p, hp⟩
      have hpx : p.1.1 = x := Total.toInf_injective
        ((congrArg (fun z : StratumGraph n j L l ↦ z.1.1) hp :).trans hq₀.symm)
      have hb : F p = b := congrArg Prod.snd hp
      rw [hf p hpx] at hb
      subst hb
      refine ⟨rfl, ?_⟩
      rw [hT, LinearEquiv.symm_apply_apply]
      exact (congrArg (fun z : StratumGraph n j L l ↦ z.1.2) hp :).symm
    · rintro ⟨hb, rfl⟩
      let w := f.symm b.snd
      refine ⟨⟨(x, w.1), ⟨hx, w.2⟩, p₀.2.2⟩, Prod.ext (Prod.ext hq₀ (hT w).symm) ?_⟩
      obtain ⟨bp, bs⟩ := b
      obtain rfl : bp = a := hb
      exact (hf ⟨(x, w.1), ⟨hx, w.2⟩, p₀.2.2⟩ rfl).trans
        (congrArg (TotalSpace.mk bp) (f.apply_symm_apply bs))
  have hframe : ∀ i : Fin (n - j),
      v.2 (i.castLE (Nat.sub_le _ _)) = T (f.symm (EuclideanSpace.single i (1 : ℝ))) := by
    intro i
    have h := hd (i.castLE (Nat.sub_le _ _))
    rw [dif_pos (show ((i.castLE (Nat.sub_le _ _) : Fin n) : ℕ) < n - j from i.2)] at h
    exact ((hmem _ _).1 h).2
  rw [hmem, hv]
  refine and_congr_right fun _ ↦ ?_
  rw [show T (f.symm b.snd) = (∑ i : Fin (n - j), b.snd i • (v.2 (i.castLE (Nat.sub_le _ _))).1,
    ∑ i : Fin (n - j), b.snd i • (v.2 (i.castLE (Nat.sub_le _ _))).2) from ?_]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (n - j)) ℝ).sum_repr b.snd]
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul,
    hframe]
  exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

/-- Over a point with a frame there is only its label. -/
theorem IsFrameAt.proj_eq (hG : IsFramedGraph σ c G) {q : TotalInf n l}
    {v : WithDiscreteTopology L × (Fin n → Canon.Bordism.Ambient n)} (h : IsFrameAt G q v)
    {z : StratumGraph n j L l} (hz : z ∈ G) (hzq : z.1.1 = q) : z.2.proj = v.1 := by
  subst hzq
  exact ((h.mem_iff hG z.1.2 z.2).1 hz).1

variable {X : SingularityShape n k}

/-- The time component of a vector which vanishes before the direction `i` is of the form read by
the framing of a link. -/
theorem exists_linkDirection {i : ℕ} (hi : i < n) (t : Fin n → ℝ)
    (ht : ∀ d : Fin n, (d : ℕ) < i → t d = 0) :
    ∃ (b : ℝ) (w : EuclideanSpace ℝ (Fin (n - (i + 1)))), t = linkDirection n i b w := by
  refine ⟨t ⟨i, hi⟩, WithLp.toLp 2 fun q ↦ t ⟨i + 1 + q, by omega⟩, funext fun d ↦ ?_⟩
  simp only [linkDirection]
  split_ifs with h₁ h₂
  · exact congrArg t (Fin.ext (show (d : ℕ) = i + 1 + ((d : ℕ) - (i + 1)) by omega))
  · exact congrArg t (Fin.ext h₂)
  · exact ht d (by omega)

/-- A point of the product with a cone is the sum of its parts in one way. -/
theorem eq_of_conePoint_eq (i : Fin k) {a a' : ℝ} {v v' u u' : ℕ → ℝ}
    (hu : ∀ p ∉ stratumCoords k ((i : ℕ) + 1), u p = 0)
    (hu' : ∀ p ∉ stratumCoords k ((i : ℕ) + 1), u' p = 0)
    (h : Pi.single (radialCoord k i) a + linkEmb k i v + u =
      Pi.single (radialCoord k i) a' + linkEmb k i v' + u') :
    a = a' ∧ v = v' ∧ u = u' := by
  have hrad : radialCoord k i ∉ stratumCoords k ((i : ℕ) + 1) := by
    rintro (h | ⟨h, -⟩) <;> simp only [radialCoord] at h <;> omega
  have hlink : ∀ p, linkCoord k i p ∉ stratumCoords k ((i : ℕ) + 1) := by
    intro p hp
    rcases lt_or_ge p (i : ℕ) with hp' | hp'
    · rw [linkCoord_of_lt hp'] at hp
      rcases hp with hp | ⟨hp, -⟩ <;> omega
    · rw [linkCoord_of_le hp'] at hp
      rcases hp with hp | ⟨-, hp⟩
      · omega
      · exact not_dvd_linkBody i (p - i) (by rwa [Nat.add_sub_cancel_left] at hp)
  have ha : a = a' := by
    have e := congrFun h (radialCoord k i)
    simpa [hu _ hrad, hu' _ hrad, linkEmb_eq_zero (linkCoord_ne_radialCoord i.isLt)] using e
  have hv : v = v' := funext fun p ↦ by
    have e := congrFun h (linkCoord k i p)
    simpa [hu _ (hlink p), hu' _ (hlink p), linkEmb_apply_linkCoord i.isLt.le,
      Pi.single_eq_of_ne (linkCoord_ne_radialCoord i.isLt p)] using e
  subst ha hv
  exact ⟨rfl, rfl, add_left_cancel h⟩

/-- A point of a link, translated to the time of another one. -/
theorem link_translate {i : Fin k} {x : X.Label i.succ} (hlink : X.IsLink i x)
    {j : Fin ((i : ℕ) + 1)}
    {z z₀ : StratumGraph n j (X.Label (j.castLE (Nat.succ_le_succ i.isLt.le))) 0}
    (hz : z ∈ X.link i x j) (hz₀ : z₀ ∈ X.link i x j) (hx : z.1.1.1 = z₀.1.1.1) :
    ((z₀.1.1, z.1.2), z.2) ∈ X.link i x j := by
  have hs : z.1.1.2.2 = z₀.1.1.2.2 := Subsingleton.elim _ _
  have h := (hlink.2 j z hz).2 z₀.1.1.2.1
    (fun d hd ↦ ((hlink.2 j z₀ hz₀).1 d hd).1.trans ((hlink.2 j z hz).1 d hd).1.symm) (by
      rw [hs]
      exact (hlink.1.1 j).subset_box 0 hz₀)
  rw [hx, hs] at h
  exact h

/-- **Frames within a collar.**  Where the stratum `j` of a tuple is the product of the stratum
`i + 1` with the cones on the links, a frame of it is a point of the product with cone vectors
over a frame of the stratum `i + 1`. -/
theorem isFrameAt_iff_cone (hk : k ≤ n) (hlink : ∀ i x, X.IsLink i x) (p : X.Tuple m K l)
    {i : Fin k} {j : Fin ((i : ℕ) + 1)} {β : Fin m} {q : TotalInf n l}
    (hq : ∀ z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l, z.1.1 = q →
      (z ∈ p.1.2 (j.castLE (Nat.succ_le_succ i.isLt.le)) β ↔
        z ∈ X.coneGraph i j (p.1.2 i.succ β)))
    (a : X.Label (j.castLE (Nat.succ_le_succ i.isLt.le)))
    (e : Fin n → Canon.Bordism.Ambient n) :
    IsFrameAt (p.1.2 (j.castLE (Nat.succ_le_succ i.isLt.le)) β) q
        (WithTopology.toTopology ⊥ a, e) ↔
      ∃ (u : TotalInf n l) (x : X.Label i.succ) (fr : Fin n → Canon.Bordism.Ambient n),
        IsFrameAt (p.1.2 i.succ β) u (WithTopology.toTopology ⊥ x, fr) ∧
        ∃ zE ∈ X.link i x j, ∃ r₀ : ℝ, 0 ≤ r₀ ∧
          q = (Pi.single (radialCoord k i) r₀ + linkEmb k i zE.1.1.1 + u.1, u.2) ∧
          a = zE.2.proj.ofTopology ∧
          ∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
              IsConeVector X i x j zE.1.1 fr ⟨d, hd⟩ (e d)
            else e d = 0 := by
  obtain ⟨rS, σS, -, hσS⟩ := p.2.1 i.succ
  obtain ⟨rj, σj, -, hσj⟩ := p.2.1 (j.castLE (Nat.succ_le_succ i.isLt.le))
  have hsupp : ∀ z ∈ p.1.2 i.succ β, ∀ y ∉ stratumCoords k ((i : ℕ) + 1), z.1.1.1 y = 0 :=
    fun z hz y hy ↦ (p.2.2.1 i.succ β z hz y hy).1
  constructor
  · intro h
    obtain ⟨z₀, hz₀, hz₀q, hz₀a⟩ := h.1
    obtain ⟨zS, hzS, zE, hzE, r₀, b₀, hr₀, h1, h2, h3, h4⟩ := (hq z₀ hz₀q).1 hz₀
    obtain ⟨⟨x, fr⟩, hfr⟩ := exists_isFrameAt (hσS β).2.1 (hσS β).2.2 hzS
    have hx : zS.2.proj = x := hfr.proj_eq (hσS β).2.2 hzS rfl
    refine ⟨zS.1.1, x.ofTopology, fr, hfr, zE, by rw [← hx]; exact hzE, r₀, hr₀,
      hz₀q.symm.trans h1, ?_, fun d ↦ ?_⟩
    · rw [← h4, hz₀a]
    have hd := h.2 d
    by_cases hdn : (d : ℕ) < n - (j : ℕ)
    · rw [dif_pos hdn]
      rw [dif_pos (show (d : ℕ) < n - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)
        from hdn)] at hd
      obtain ⟨zS', hzS', zE', hzE', r₁, b₁, -, h1', h2', h3', h4'⟩ := (hq _ rfl).1 hd
      obtain ⟨-, hvE, huS⟩ := eq_of_conePoint_eq i (hsupp zS' hzS') (hsupp zS hzS)
        ((congrArg Prod.fst h1').symm.trans ((congrArg Prod.fst (hz₀q.symm.trans h1) :)))
      have hu : zS'.1.1 = zS.1.1 := Prod.ext huS
        ((congrArg Prod.snd h1').symm.trans ((congrArg Prod.snd (hz₀q.symm.trans h1) :)))
      have hmem : ((zS.1.1, zS'.1.2), zS'.2) ∈ p.1.2 i.succ β := hu ▸ hzS'
      obtain ⟨hx', hvec⟩ := (hfr.mem_iff (hσS β).2.2 _ _).1 hmem
      have hzE'' : zE' ∈ X.link i x.ofTopology j := by
        rw [← show zS'.2.proj = x from hx']
        exact hzE'
      refine ⟨_, link_translate (hlink i _) hzE'' (by rw [← hx]; exact hzE) hvE, rfl, ?_, b₁,
        zS'.2.snd, h3', h2'.trans ?_⟩
      · exact (congrArg TotalSpace.snd h4').symm
      · rw [hvec]
        rfl
    · rw [dif_neg hdn]
      rwa [dif_neg (show ¬(d : ℕ) < n - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)
        from hdn)] at hd
  · rintro ⟨u, x, fr, hfr, zE, hzE, r₀, hr₀, rfl, rfl, hd⟩
    obtain ⟨b₀, w₀, hw₀⟩ := exists_linkDirection (show (i : ℕ) < n by omega) zE.1.2.2
      fun d hd ↦ ((hlink i x).2 j zE hzE).1 d hd |>.2
    have cone : ∀ zE' ∈ X.link i x j, zE'.1.1 = zE.1.1 →
        ∀ (b : ℝ) (w : EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1)))),
          zE'.1.2.2 = linkDirection n i b w →
          (((((Pi.single (radialCoord k i) r₀ + linkEmb k i zE.1.1.1 + u.1, u.2) : TotalInf n l),
            ((Pi.single (radialCoord k i) b + linkEmb k i zE'.1.2.1 +
                ∑ q, w q • (fr (q.castLE (Nat.sub_le _ _))).1,
              ∑ q, w q • (fr (q.castLE (Nat.sub_le _ _))).2) : Canon.Bordism.Ambient n)), zE'.2) :
            X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l) ∈
              p.1.2 (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
      intro zE' hzE' heq b w hw
      refine (hq _ rfl).2 ⟨((u, (∑ q, w q • (fr (q.castLE (Nat.sub_le _ _))).1,
          ∑ q, w q • (fr (q.castLE (Nat.sub_le _ _))).2)),
          ⟨WithTopology.toTopology ⊥ x, w⟩), (hfr.mem_iff (hσS β).2.2 _ _).2 ⟨rfl, rfl⟩,
        zE', hzE', r₀, b, hr₀, ?_, rfl, hw, rfl⟩
      rw [show zE'.1.1.1 = zE.1.1.1 by rw [heq]]
    have h₀ := cone zE hzE rfl b₀ w₀ hw₀
    refine ⟨⟨_, h₀, rfl, rfl⟩, fun d ↦ ?_⟩
    have hd' := hd d
    by_cases hdn : (d : ℕ) < n - (j : ℕ)
    · rw [dif_pos hdn] at hd'
      obtain ⟨zE', hzE', heq, hsnd, b, w, hw, he⟩ := hd'
      rw [dif_pos (show (d : ℕ) < n - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)
        from hdn)]
      have h₁ := cone zE' hzE' heq b w hw
      obtain ⟨v, hv⟩ := exists_isFrameAt (hσj β).2.1 (hσj β).2.2 h₀
      have hproj : zE'.2.proj = zE.2.proj :=
        (hv.proj_eq (hσj β).2.2 h₁ rfl).trans (hv.proj_eq (hσj β).2.2 h₀ rfl).symm
      show ((_, e d), _) ∈ _
      rw [he]
      convert h₁ using 2
      exact TotalSpace.ext hproj.symm (heq_of_eq hsnd.symm)
    · rw [dif_neg hdn] at hd'
      rw [dif_neg (show ¬(d : ℕ) < n - ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)
        from hdn)]
      exact hd'

end CobordismSingularities.Excision
