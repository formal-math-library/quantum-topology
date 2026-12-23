/-
The surgered simple knot is simply connected when the slope and the group of the knot kill each
other.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Sides
import Canon.Lemmas.FloerApplications.LensSpace.BergeGroup.Access
import Canon.Lemmas.FloerApplications.LensSpace.BergeWords.Basic
import Canon.Lemmas.Manifold3.SurgeryGroup

/-!
# The fundamental group of the surgered simple knot

The embedding of the complement of the simple knot in an integral surgery is onto on fundamental
groups, and a loop along the slope, on any parallel torus and from any starting point, dies there.
So the surgery is simply connected as soon as every homomorphism of the knot group that kills such
a loop is trivial, in particular when two generators satisfy the two words of a trivialising pair.

## Main results

* `FarFloer.LensBerge.TubedKnot.exteriorEquiv`: the two descriptions of the knot complement.
* `FarFloer.LensBerge.Surgered.map_embed_slope_eq_one`: the slope dies.
* `FarFloer.LensBerge.Surgered.simplyConnectedSpace_of_forall`: the criterion.
* `FarFloer.LensBerge.Surgered.simplyConnectedSpace_of_killsBoth`: from the words of a
  trivialising pair.
-/

open Set Metric Real unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensBerge

variable {d : Datum} {L : Type} [TopologicalSpace L] [T2Space L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
  {oL : Manifold.Orientation (𝓡 3) L} {S : TubedKnot d oL} {n : ℤ}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- The complement of the simple knot is path connected. -/
theorem TubedKnot.pathConnectedSpace_complement (S : TubedKnot d oL) :
    PathConnectedSpace ↥S.knot.complement := by
  have : PathConnectedSpace S3 :=
    haveI : SimplyConnectedSpace S3 :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    inferInstance
  have : PathConnectedSpace L := S.proj.surjective.pathConnectedSpace S.proj.continuous
  refine isPathConnected_iff_pathConnectedSpace.1 ?_
  rw [Knot.Tube.coe_complement_eq_compl_range]
  exact S.tube.isPathConnected_compl_range 0

omit [T2Space M] in
/-- The image of a loop along the slope, at any radius and from any point, is null-homotopic in
the surgery. -/
theorem Surgered.map_embed_slope_eq_one (R : Surgered S n oM) {y : S.knot.complement}
    (c : Path y y) (u t : ℝ) (hc : ∀ s : I, (c s : L) = S.tube 0 (2 * π * s,
      Complex.exp ((u : ℂ) + ((n * (2 * π * s) - t : ℝ) : ℂ) * Complex.I))) :
    FundamentalGroup.map (⟨R.embed, R.isOpenEmbedding_embed.continuous⟩ : C(S.knot.complement, M))
      y (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) = 1 := by
  have he := R.isOpenEmbedding_embed.continuous
  have hec : ∀ s : I, R.embed (c s) =
      R.solid (t, Complex.exp ((u : ℂ) + ((2 * π * s : ℝ) : ℂ) * Complex.I)) := fun s =>
    R.embed_eq _ t u (2 * π * s) (hc s)
  have hy : R.embed y = R.solid (t, Complex.exp u) := by
    have h := hec 0
    rw [c.source] at h
    simpa using h
  let circ : Path (Complex.exp u) (Complex.exp u) :=
    { toFun := fun s => Complex.exp ((u : ℂ) + ((2 * π * s : ℝ) : ℂ) * Complex.I)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [Complex.exp_add, Complex.exp_two_pi_mul_I] }
  have hcont : Continuous fun w : ℂ => R.solid (t, w) :=
    R.contMDiff_solid.continuous.comp (by fun_prop)
  have h1 : (c.map he).Homotopic (Path.refl (R.embed y)) := by
    have h2 := (SimplyConnectedSpace.paths_homotopic circ (Path.refl _)).map
      ⟨fun w : ℂ => R.solid (t, w), hcont⟩
    have e1 : c.map he = (circ.map hcont).cast hy hy := by
      ext s
      exact hec s
    have e2 : Path.refl (R.embed y) = ((Path.refl (Complex.exp u)).map hcont).cast hy hy := by
      ext s
      exact hy
    rw [e1, e2]
    exact h2
  exact Quotient.sound h1

/-- The embedding of the complement is onto on fundamental groups. -/
theorem Surgered.map_embed_surjective (R : Surgered S n oM) (y : S.knot.complement) :
    Function.Surjective (FundamentalGroup.map
      (⟨R.embed, R.isOpenEmbedding_embed.continuous⟩ : C(S.knot.complement, M)) y) := by
  have := S.pathConnectedSpace_complement
  refine Manifold3.SurgeryData.map_surjective (T := S.tube) (p := ![n]) (q := ![1]) (r := ![-1])
    (s := ![0]) (h := fun _ => R.solid) R.isOpenEmbedding_embed.isEmbedding
    (fun _ => R.contMDiff_solid)
    (fun _ x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (R.preserves_solid x))
    (by rw [iUnion_const, R.range_union_range]) (fun i => by simp) (fun i y t u θ hy => ?_) y
  refine R.embed_eq y t u θ ?_
  obtain rfl := Subsingleton.elim i 0
  rw [hy]
  simp [sub_eq_add_neg]

/-- The complement of the knot in coordinates is the complement of the knot. -/
def TubedKnot.exteriorEquiv (S : TubedKnot d oL) :
    d.Exterior S.proj.toFun ≃ₜ ↥S.knot.complement :=
  Homeomorph.setCongr (by rw [Knot.Tube.coe_complement_eq_compl_range, S.knotSet_eq])

/-- **The criterion for a simply connected surgery**: every homomorphism of the knot group that
kills a loop along the slope, moved to the base point by some path, is trivial. -/
theorem Surgered.simplyConnectedSpace_of_forall (R : Surgered S n oM)
    {y b : d.Exterior S.proj.toFun}
    (η : Path.Homotopic.Quotient b y) (c : Path y y) (u t : ℝ)
    (hc : ∀ s : I, (c s : L) = S.tube 0 (2 * π * s,
      Complex.exp ((u : ℂ) + ((n * (2 * π * s) - t : ℝ) : ℂ) * Complex.I)))
    (hkill : ∀ (G : Type) [Group G] (φ : FundamentalGroup (d.Exterior S.proj.toFun) b →* G),
      φ (FundamentalGroup.fromPath
        ((η.trans (Path.Homotopic.Quotient.mk c)).trans η.symm)) = 1 → φ = 1) :
    SimplyConnectedSpace M := by
  let Φ := S.exteriorEquiv
  let e₀ : C(S.knot.complement, M) := ⟨R.embed, R.isOpenEmbedding_embed.continuous⟩
  let e : C(d.Exterior S.proj.toFun, M) := e₀.comp Φ
  have := S.pathConnectedSpace_complement
  have := Φ.symm.surjective.pathConnectedSpace Φ.symm.continuous
  have hmap : ∀ g, FundamentalGroup.map e b g =
      FundamentalGroup.map e₀ (Φ b)
        (FundamentalGroup.map (Φ : C(d.Exterior S.proj.toFun, ↥S.knot.complement)) b g) := fun g => by
    induction g using Quotient.inductionOn with
    | _ l => rfl
  have htriv : FundamentalGroup.map e b = 1 := hkill _ _ <| by
    have h1 : Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk c) e =
        Path.Homotopic.Quotient.refl (e y) := R.map_embed_slope_eq_one (c.map Φ.continuous) u t hc
    show Path.Homotopic.Quotient.map ((η.trans (Path.Homotopic.Quotient.mk c)).trans η.symm) e =
      Path.Homotopic.Quotient.refl (e b)
    induction η using Path.Homotopic.Quotient.ind with
    | mk η =>
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
        Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map _ e,
        Path.Homotopic.Quotient.mk_map _ e, h1, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_map _ e,
        Path.Homotopic.Quotient.trans_symm]
  have : Subsingleton (FundamentalGroup M (e b)) := subsingleton_of_forall_eq 1 fun g => by
    obtain ⟨g₀, rfl⟩ := R.map_embed_surjective (Φ b) g
    obtain ⟨g', rfl⟩ := (FundamentalGroup.map_homeomorph_bijective Φ b).2 g₀
    exact (hmap g').symm.trans (DFunLike.congr_fun htriv g')
  have hsolid : IsPathConnected (range R.solid) :=
    isPathConnected_range R.contMDiff_solid.continuous
  have hy : e y ∈ range R.solid := by
    refine ⟨_, (R.embed_eq (Φ y) t u 0 ?_).symm⟩
    show (y : L) = _
    rw [← c.source, hc 0]
    simp
  have : PathConnectedSpace M := pathConnectedSpace_iff_univ.2 <| by
    rw [← R.range_union_range, show range R.embed = range e from (Φ.surjective.range_comp R.embed).symm]
    exact (isPathConnected_range e.continuous).union hsolid ⟨_, mem_range_self y, hy⟩
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x γ => ?_⟩
  have : Subsingleton (FundamentalGroup M x) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (e b) x).symm.injective.subsingleton
  exact Quotient.exact (Subsingleton.elim (α := FundamentalGroup M x) ⟦γ⟧ ⟦Path.refl x⟧)

/-- **The surgery is simply connected** when two generators of the knot group satisfy the word of
the lens space and the slope is the second word of a trivialising pair. -/
theorem Surgered.simplyConnectedSpace_of_killsBoth (R : Surgered S n oM)
    {y b : d.Exterior S.proj.toFun} (η : Path.Homotopic.Quotient b y) (c : Path y y) (u t : ℝ)
    (hc : ∀ s : I, (c s : L) = S.tube 0 (2 * π * s,
      Complex.exp ((u : ℂ) + ((n * (2 * π * s) - t : ℝ) : ℂ) * Complex.I)))
    {X Y : FundamentalGroup (d.Exterior S.proj.toFun) b} (hgen : Subgroup.closure {X, Y} = ⊤)
    {P Q H A : ℕ} {m : Bool} (hkills : BergeWords.KillsBoth P Q H A m)
    (hlens : BergeWords.segment X Y (BergeWords.hit P Q A) 0 P = 1)
    (hslope : IsConj
      (BergeWords.segment X Y (BergeWords.hit P Q A) 1 (H - 1) * BergeWords.letter X Y m)
      (FundamentalGroup.fromPath ((η.trans (Path.Homotopic.Quotient.mk c)).trans η.symm))) :
    SimplyConnectedSpace M := by
  refine R.simplyConnectedSpace_of_forall η c u t hc fun G _ φ hφ => ?_
  obtain ⟨g, hg⟩ := isConj_iff.1 hslope
  rw [← hg, map_mul, map_mul, map_inv, conj_eq_one_iff, map_mul, BergeWords.map_segment,
    show φ (BergeWords.letter X Y m) = BergeWords.letter (φ X) (φ Y) m by cases m <;> rfl] at hφ
  have h1 := congrArg φ hlens
  rw [BergeWords.map_segment, map_one] at h1
  obtain ⟨hX, hY⟩ := hkills G _ _ h1 hφ
  exact MonoidHom.eq_of_eqOn_top fun g _ => by
    have hg : g ∈ Subgroup.closure {X, Y} := hgen ▸ Subgroup.mem_top g
    exact MonoidHom.eqOn_closure (fun z hz => by rcases hz with rfl | rfl <;> simp [hX, hY]) hg

end FarFloer.LensBerge

end
