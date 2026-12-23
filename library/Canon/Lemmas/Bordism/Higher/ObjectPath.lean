import Canon.Lemmas.Bordism.Higher.MidpointFunctor
import Canon.Lemmas.Bordism.Higher.PullbackFamily
import Canon.Lemmas.HigherCat.EdgeNaturality

/-!
# Paths of objects are moved to constant ones

A path of objects of the bordisms cut along one direction is a family of cylinders. Such a family is
joined by arrows that are cylinders to a constant one.

## Main definitions

* `HigherBord.OneBord.IsPullback`: a family is pulled back from a path of objects.

## Main results

* `HigherBord.OneBord.exists_isPullback`: a path of objects is pulled back along smooth maps of
  heights and times.
* `HigherBord.OneBord.exists_eqvGen_isMovedTo`: a path of objects is moved to a constant one.
-/

open Set Function CategoryTheory Opposite Simplicial HigherCat
open scoped Manifold ContDiff

namespace HigherBord.OneBord

open Unoriented.BordismB (ClosedManifold)

variable {k l m : ℕ}

/-- Intervals in the direction of the arrows, the only one. -/
def only (J : IntSimplex m l) (i : Fin 1) :
    IntSimplex ((consFunctor 0).obj (⦋m⦌, zeroIndex 0) i).len l :=
  Fin.cases (motive := fun i => IntSimplex ((consFunctor 0).obj (⦋m⦌, zeroIndex 0) i).len l) J
    (fun i => i.elim0) i

/-- The family `A` with the intervals `J` is pulled back from the path `p` of objects along the map
`(H, Q)` of heights and times. -/
def IsPullback (p : ((OneBord k).zeroSlice _⦋0⦌) _⦋1⦌) (J : IntSimplex m 1) (H Q : ℝ × ℝ → ℝ)
    (A : ((OneBord k).zeroSlice _⦋m⦌) _⦋1⦌) : Prop :=
  (tuple A).1.1 = only J ∧
    (tuple A).1.2 0 = {x | x.2 ∈ boxFamily (only J) ∧ (x.1, (fun _ => H (x.2.1 0, x.2.2.1 1)),
      ExtSimplex.segment (Q (x.2.1 0, x.2.2.1 1))) ∈ (tuple p).1.2 0}

/-- A path of objects is pulled back along a smooth map `(H, Q)` that sends the box of the intervals
`J` to the box of the path. -/
theorem exists_isPullback (p : ((OneBord k).zeroSlice _⦋0⦌) _⦋1⦌) (J : IntSimplex m 1)
    {H Q : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hQ : ContDiff ℝ ∞ Q)
    (hbox : ∀ c u, J.a 0 (ExtSimplex.segment u) < c → c < J.b (Fin.last m) (ExtSimplex.segment u) →
      ((tuple p).1.1 0).a 0 (ExtSimplex.segment (Q (c, u))) < H (c, u) ∧
        H (c, u) < ((tuple p).1.1 0).b 0 (ExtSimplex.segment (Q (c, u)))) :
    ∃ A : ((OneBord k).zeroSlice _⦋m⦌) _⦋1⦌, IsPullback p J H Q A := by
  obtain ⟨r, hr⟩ := (tuple p).2.1
  obtain ⟨σ, hI, hM⟩ := hr 0
  have hc : ContDiff ℝ ∞ fun y : ℝ × (Fin 2 → ℝ) => (y.1, y.2 1) :=
    contDiff_fst.prodMk ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_snd)
  obtain ⟨τ, hτI, hτM⟩ := σ.exists_pullback (only J) (hH.comp hc)
    (q := fun y => ExtSimplex.segment (Q (y.1, y.2 1)))
    (ExtSimplex.contDiff_segment.comp (hQ.comp hc)) fun c s h1 h2 => by
      rw [← ExtSimplex.segment_coord s] at h1 h2
      have h3 := hbox c (s.1 1) h1 h2
      rw [hI]
      exact ⟨h3.1, h3.2, 0, h3.1.le, h3.2.le⟩
  refine ⟨⟨(only J, fun _ => Total.toInf '' τ.M), ⟨r, fun _ => ⟨τ, hτI, rfl⟩⟩,
    fun i j hij => (hij (Subsingleton.elim i j)).elim⟩, rfl, ?_⟩
  show Total.toInf '' τ.M = _
  rw [hτM, ← hM]
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨hy, _, hy', rfl⟩
  · rintro ⟨hx, y, hy, hyx⟩
    have h1 : extendZero r y.1 = x.1 := congrArg Prod.fst hyx
    exact ⟨(y.1, x.2), ⟨hx, (congrArg (fun z => ((y.1, z) : Total r 1 1) ∈ σ.M)
      (congrArg Prod.snd hyx)).mp hy⟩, Prod.ext h1 rfl⟩

/-- Only the map on the box of the intervals matters. -/
theorem IsPullback.congr {p : ((OneBord k).zeroSlice _⦋0⦌) _⦋1⦌} {J : IntSimplex m 1}
    {H Q H' Q' : ℝ × ℝ → ℝ} {A : ((OneBord k).zeroSlice _⦋m⦌) _⦋1⦌} (h : IsPullback p J H Q A)
    (hJ : ∀ c u, J.a 0 (ExtSimplex.segment u) < c → c < J.b (Fin.last m) (ExtSimplex.segment u) →
      H (c, u) = H' (c, u) ∧ Q (c, u) = Q' (c, u)) : IsPullback p J H' Q' A := by
  refine ⟨h.1, h.2.trans (Set.ext fun x => and_congr_right fun hx => ?_)⟩
  have h1 := hx 0
  obtain ⟨h2, h3⟩ := hJ (x.2.1 0) (x.2.2.1 1) (by rw [ExtSimplex.segment_coord]; exact h1.1)
    (by rw [ExtSimplex.segment_coord]; exact h1.2)
  rw [h2, h3]

/-- A pullback is determined. -/
theorem IsPullback.unique {p : ((OneBord k).zeroSlice _⦋0⦌) _⦋1⦌} {J : IntSimplex m 1}
    {H Q : ℝ × ℝ → ℝ} {A A' : ((OneBord k).zeroSlice _⦋m⦌) _⦋1⦌} (h : IsPullback p J H Q A)
    (h' : IsPullback p J H Q A') : A = A' := by
  refine PBordGamma.ext (h.1.trans h'.1.symm) (funext fun β => ?_)
  rw [Subsingleton.elim β 0]
  exact h.2.trans h'.2.symm

/-- The families at the two intervals of a pullback are pullbacks. -/
theorem IsPullback.face {p : ((OneBord k).zeroSlice _⦋0⦌) _⦋1⦌} {J : IntSimplex 1 1}
    {H Q : ℝ × ℝ → ℝ} {A : ((OneBord k).zeroSlice _⦋1⦌) _⦋1⦌} (h : IsPullback p J H Q A)
    (i : Fin 2) :
    IsPullback p (J.reindex (SimplexCategory.δ i).toOrderHom) H Q
      (((OneBord k).zeroSlice.δ i).app (op ⦋1⦌) A) := by
  have hI : (tuple (((OneBord k).zeroSlice.δ i).app (op ⦋1⦌) A)).1.1 =
      only (J.reindex (SimplexCategory.δ i).toOrderHom) :=
    funext (Fin.cases (congrArg (fun I => (I 0).reindex (SimplexCategory.δ i).toOrderHom) h.1)
      fun j => j.elim0)
  refine ⟨hI, ?_⟩
  have hM : (tuple (((OneBord k).zeroSlice.δ i).app (op ⦋1⦌) A)).1.2 0 =
    (tuple A).1.2 0 ∩ Prod.snd ⁻¹' boxFamily
      (tuple (((OneBord k).zeroSlice.δ i).app (op ⦋1⦌) A)).1.1 := rfl
  rw [hM, hI, h.2]
  refine Set.ext fun x => ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨fun j => ?_, hx.2⟩, hx.1⟩⟩
  have h1 := hx.1 0
  rw [Subsingleton.elim j 0]
  exact ⟨(J.a_mono _ _ (Fin.zero_le _) _).trans_lt h1.1,
    h1.2.trans_le (J.b_mono _ _ (Fin.le_last _) _)⟩

/-- The value of an arrow whose manifold is that of an object is an isomorphism: all its heights are
regular. -/
theorem isIso_of_total_eq {a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌}
    {x : ((OneBord k).zeroSlice _⦋0⦌) _⦋0⦌} (hM : (tuple a).1.2 0 = (tuple x).1.2 0)
    (ha : ((tuple x).1.1 0).a 0 (ExtSimplex.vertex 0) ≤ ((tuple a).1.1 0).a 0 (ExtSimplex.vertex 0))
    (hb : ((tuple a).1.1 0).b (Fin.last _) (ExtSimplex.vertex 0) ≤
      ((tuple x).1.1 0).b 0 (ExtSimplex.vertex 0)) {M N : ClosedManifold k}
    {i : M.carrier → ℕ → ℝ} (hi : IsStablyPlaced ((tuple a).midFibre 0 (ExtSimplex.vertex 0)) i)
    {i' : N.carrier → ℕ → ℝ}
    (hi' : IsStablyPlaced ((tuple a).midFibre (Fin.last _) (ExtSimplex.vertex 0)) i') {f : M ⟶ N}
    (hf : IsStableSlab ((tuple a).midSlab 0 (Fin.last _) (ExtSimplex.vertex 0)) i i' f) :
    IsIso f := by
  obtain ⟨r, hr⟩ := (tuple x).2.1
  obtain ⟨σ, hI, hσ⟩ := hr 0
  rw [StablePBordTuple.midFibre, hM, ← hσ] at hi hi'
  rw [StablePBordTuple.midSlab, hM, ← hσ] at hf
  have hbox : ∀ t ∈ Icc (0 : ℝ) 1, (σ.I 0).a 0 (ExtSimplex.vertex 0) <
      ((tuple a).midHeight (Fin.last _) (ExtSimplex.vertex 0) -
        (tuple a).midHeight 0 (ExtSimplex.vertex 0)) * t +
          (tuple a).midHeight 0 (ExtSimplex.vertex 0) ∧
      ((tuple a).midHeight (Fin.last _) (ExtSimplex.vertex 0) -
        (tuple a).midHeight 0 (ExtSimplex.vertex 0)) * t +
          (tuple a).midHeight 0 (ExtSimplex.vertex 0) <
        (σ.I 0).b (Fin.last _) (ExtSimplex.vertex 0) := fun t ht => by
    have h := (tuple a).between_mem_box 0 (Fin.last _) (ExtSimplex.vertex 0) ht
    rw [hI]
    exact ⟨ha.trans_lt h.1, h.2.trans_le hb⟩
  obtain ⟨φ, rfl⟩ := σ.exists_diffeo_of_cut (by fun_prop) contDiff_const hbox
    (fun t ht => ⟨0, (hbox t ht).1.le, (hbox t ht).2.le⟩) (by rwa [mul_zero, zero_add])
    (by rwa [mul_one, sub_add_cancel]) hf
  exact Unoriented.BordismB.isIso_mk_ofDiffeo φ

/-- The interval from the first left end to the last right end. -/
def hull (J : IntSimplex m l) : IntSimplex 0 l where
  a _ := J.a 0
  b _ := J.b (Fin.last m)
  smooth_a _ := J.smooth_a 0
  smooth_b _ := J.smooth_b _
  lt _ s := (J.lt 0 s).trans_le (J.b_mono 0 _ (Fin.zero_le _) s)
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- The families at the two intervals of a pullback are moved to each other. -/
theorem IsPullback.isMovedTo {p : ((OneBord k).zeroSlice _⦋0⦌) _⦋1⦌} {J : IntSimplex 1 1}
    {H Q : ℝ × ℝ → ℝ} {A : ((OneBord k).zeroSlice _⦋1⦌) _⦋1⦌} (h : IsPullback p J H Q A)
    (hH : ContDiff ℝ ∞ H) (hQ : ContDiff ℝ ∞ Q)
    (hbox : ∀ c u, J.a 0 (ExtSimplex.segment u) < c → c < J.b (Fin.last 1) (ExtSimplex.segment u) →
      ((tuple p).1.1 0).a 0 (ExtSimplex.segment (Q (c, u))) < H (c, u) ∧
        H (c, u) < ((tuple p).1.1 0).b 0 (ExtSimplex.segment (Q (c, u)))) :
    IsMovedTo (edgeValues k).functor (((OneBord k).zeroSlice.δ 1).app (op ⦋1⦌) A)
      (((OneBord k).zeroSlice.δ 0).app (op ⦋1⦌) A) := by
  refine ⟨A, rfl, rfl, fun i x y hs ht => ?_⟩
  obtain ⟨A₀, h₀⟩ := exists_isPullback p (hull J) hH hQ hbox
  have hM : (tuple A).1.2 0 = (tuple A₀).1.2 0 := h.2.trans (Eq.trans ?_ h₀.2.symm)
  · rw [(edgeValues k).functor_map_homOfEdge]
    refine isIso_of_total_eq (a := ((OneBord k).zeroSlice _⦋1⦌).δ i A)
      (x := ((OneBord k).zeroSlice _⦋0⦌).δ i A₀) ?_ ?_ ?_ (isStablyPlaced_source hs)
      (isStablyPlaced_target ht) (exists_arrow hs ht).choose_spec
    · exact congrArg (TotalInf.map (SimplexCategory.δ i).toOrderHom ⁻¹' ·) hM
    · show ((tuple A₀).1.1 0).a 0 _ ≤ ((tuple A).1.1 0).a 0 _
      rw [h.1, h₀.1]
      rfl
    · show ((tuple A).1.1 0).b (Fin.last _) _ ≤ ((tuple A₀).1.1 0).b 0 _
      rw [h.1, h₀.1]
      rfl
  · have hJ : boxFamily (only J) = boxFamily (only (hull J)) := Set.ext fun y =>
      ⟨fun hy => Fin.cases (hy 0) fun i => i.elim0, fun hy => Fin.cases (hy 0) fun i => i.elim0⟩
    rw [hJ]

/-- Two families of intervals, the first to the left of the second. -/
def pair (I I' : IntSimplex 0 l) (ha : ∀ s, I.a 0 s ≤ I'.a 0 s) (hb : ∀ s, I.b 0 s ≤ I'.b 0 s) :
    IntSimplex 1 l where
  a := ![I.a 0, I'.a 0]
  b := ![I.b 0, I'.b 0]
  smooth_a := Fin.forall_fin_two.2 ⟨I.smooth_a 0, I'.smooth_a 0⟩
  smooth_b := Fin.forall_fin_two.2 ⟨I.smooth_b 0, I'.smooth_b 0⟩
  lt := Fin.forall_fin_two.2 ⟨I.lt 0, I'.lt 0⟩
  a_mono := by simpa [Fin.forall_fin_two] using ha
  b_mono := by simpa [Fin.forall_fin_two] using hb

/-- Objects pulled back along one map, with intervals one to the left of the other, are moved to
each other. -/
theorem isMovedTo_of_isPullback {p : ((OneBord k).zeroSlice _⦋0⦌) _⦋1⦌} {I I' : IntSimplex 0 1}
    (ha : ∀ s, I.a 0 s ≤ I'.a 0 s) (hb : ∀ s, I.b 0 s ≤ I'.b 0 s) {H Q : ℝ × ℝ → ℝ}
    (hH : ContDiff ℝ ∞ H) (hQ : ContDiff ℝ ∞ Q)
    (hbox : ∀ c u, I.a 0 (ExtSimplex.segment u) < c → c < I'.b 0 (ExtSimplex.segment u) →
      ((tuple p).1.1 0).a 0 (ExtSimplex.segment (Q (c, u))) < H (c, u) ∧
        H (c, u) < ((tuple p).1.1 0).b 0 (ExtSimplex.segment (Q (c, u))))
    {q q' : ((OneBord k).zeroSlice _⦋0⦌) _⦋1⦌} (hq : IsPullback p I H Q q)
    (hq' : IsPullback p I' H Q q') : IsMovedTo (edgeValues k).functor q q' := by
  obtain ⟨A, hA⟩ := exists_isPullback p (pair I I' ha hb) hH hQ hbox
  have h1 := hA.isMovedTo hH hQ hbox
  have hI : (pair I I' ha hb).reindex (SimplexCategory.δ 1).toOrderHom = I :=
    IntSimplex.ext (funext fun (j : Fin 1) => by rw [Subsingleton.elim j 0]; rfl)
      (funext fun (j : Fin 1) => by rw [Subsingleton.elim j 0]; rfl)
  have hI' : (pair I I' ha hb).reindex (SimplexCategory.δ 0).toOrderHom = I' :=
    IntSimplex.ext (funext fun (j : Fin 1) => by rw [Subsingleton.elim j 0]; rfl)
      (funext fun (j : Fin 1) => by rw [Subsingleton.elim j 0]; rfl)
  have h2 := hA.face 1
  have h3 := hA.face 0
  rw [hI] at h2
  rw [hI'] at h3
  rwa [h2.unique hq, h3.unique hq'] at h1

/-- A family of intervals over the extended `1`-simplex, with ends that depend on the time. -/
def interval {α β : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (h : ∀ u, α u < β u) :
    IntSimplex 0 1 where
  a _ s := α (s.1 1)
  b _ s := β (s.1 1)
  smooth_a _ := (ExtSimplex.isSmooth_iff_contDiff_segment _).2 hα
  smooth_b _ := (ExtSimplex.isSmooth_iff_contDiff_segment _).2 hβ
  lt _ s := h (s.1 1)
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- A path of objects is its own pullback. -/
theorem isPullback_self (p : ((OneBord k).zeroSlice _⦋0⦌) _⦋1⦌)
    {α β : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (h : ∀ u, α u < β u)
    (hαp : ∀ u, α u = ((tuple p).1.1 0).a 0 (ExtSimplex.segment u))
    (hβp : ∀ u, β u = ((tuple p).1.1 0).b 0 (ExtSimplex.segment u)) :
    IsPullback p (interval hα hβ h) Prod.fst Prod.snd p := by
  have hI : (tuple p).1.1 = only (interval hα hβ h) := funext <| Fin.cases
    (IntSimplex.ext
      (funext fun (j : Fin 1) => funext fun s => by
        rw [Subsingleton.elim j 0]
        exact ((hαp _).trans (congrArg _ (ExtSimplex.segment_coord s))).symm)
      (funext fun (j : Fin 1) => funext fun s => by
        rw [Subsingleton.elim j 0]
        exact ((hβp _).trans (congrArg _ (ExtSimplex.segment_coord s))).symm)) fun i => i.elim0
  refine ⟨hI, Set.ext fun x => ?_⟩
  have hx : (x.1, (fun _ => x.2.1 0), ExtSimplex.segment (x.2.2.1 1)) = x :=
    Prod.ext rfl (Prod.ext (funext fun i => congrArg x.2.1 (Subsingleton.elim 0 i))
      (ExtSimplex.segment_coord _))
  refine Iff.trans ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩ (and_congr_right fun _ => by rw [hx])
  obtain ⟨r, hr⟩ := (tuple p).2.1
  obtain ⟨σ, hσ, hM⟩ := hr 0
  rw [← hM] at h
  obtain ⟨y, hy, rfl⟩ := h
  rw [← hI, ← hσ]
  exact σ.subset_box y hy

/-- A pullback along a constant map, with a constant interval, is a constant path. -/
theorem IsPullback.eq_σ {p q : ((OneBord k).zeroSlice _⦋0⦌) _⦋1⦌} {α β c u : ℝ} (h : α < β)
    (hq : IsPullback p (interval contDiff_const contDiff_const fun _ => h) (fun _ => c) (fun _ => u)
      q) : q = ((OneBord k).zeroSlice _⦋0⦌).σ 0 (((OneBord k).zeroSlice _⦋0⦌).δ 1 q) := by
  refine PBordGamma.ext (funext fun i => ?_) (funext fun i => ?_)
  · show (tuple q).1.1 i = (((tuple q).1.1 i).spatial _).spatial _
    rw [hq.1, Subsingleton.elim i 0]
    rfl
  · rw [Subsingleton.elim i 0]
    show (tuple q).1.2 0 = TotalInf.map _ ⁻¹' (TotalInf.map _ ⁻¹' (tuple q).1.2 0)
    rw [hq.2]
    exact Set.ext fun x => and_congr_left fun _ =>
      ⟨fun h => Fin.cases (h 0) fun i => i.elim0, fun h => Fin.cases (h 0) fun i => i.elim0⟩

/-- **Paths of objects are moved to constant ones** by arrows that are cylinders. First the interval
is cut in half. The half is joined to a cylinder far to the left, over which the manifold does not
change any more, and this cylinder to one with a constant interval. -/
theorem exists_eqvGen_isMovedTo (p : ((OneBord k).zeroSlice _⦋0⦌) _⦋1⦌) :
    ∃ x, Relation.EqvGen (IsMovedTo (edgeValues k).functor) p
      (((OneBord k).zeroSlice _⦋0⦌).σ 0 x) := by
  let a : ℝ → ℝ := fun u => ((tuple p).1.1 0).a 0 (ExtSimplex.segment u)
  let b : ℝ → ℝ := fun u => ((tuple p).1.1 0).b 0 (ExtSimplex.segment u)
  have ha : ContDiff ℝ ∞ a := (ExtSimplex.isSmooth_iff_contDiff_segment _).1
    (((tuple p).1.1 0).smooth_a 0)
  have hb : ContDiff ℝ ∞ b := (ExtSimplex.isSmooth_iff_contDiff_segment _).1
    (((tuple p).1.1 0).smooth_b 0)
  have hab : ∀ u, a u < b u := fun u => ((tuple p).1.1 0).lt 0 _
  let m : ℝ → ℝ := fun u => (a u + b u) / 2
  let δ : ℝ → ℝ := fun u => (b u - a u) / 4
  let g : ℝ → ℝ := fun u => -(2 + a u ^ 2)
  have hm : ContDiff ℝ ∞ m := (ha.add hb).div_const 2
  have hδ : ContDiff ℝ ∞ δ := (hb.sub ha).div_const 4
  have hg : ContDiff ℝ ∞ g := (contDiff_const.add (ha.pow 2)).neg
  have hδ0 : ∀ u, 0 < δ u := fun u => by
    show 0 < (b u - a u) / 4
    linarith [hab u]
  have hmb : ∀ u, m u < b u := fun u => by
    show (a u + b u) / 2 < b u
    linarith [hab u]
  have ham : ∀ u, a u < m u := fun u => by
    show a u < (a u + b u) / 2
    linarith [hab u]
  have hga : ∀ u, g u + 1 < a u := fun u => by
    show -(2 + a u ^ 2) + 1 < a u
    nlinarith [sq_nonneg (a u + 1 / 2)]
  have hg0 : ∀ u, g u ≤ 0 := fun u => by
    show -(2 + a u ^ 2) ≤ 0
    nlinarith [sq_nonneg (a u)]
  have hg1 : ContDiff ℝ ∞ fun u => g u + 1 := hg.add contDiff_const
  -- the map that moves to the point `0` of the simplex to the left of the interval
  let μ : ℝ × ℝ → ℝ := fun y => Real.smoothTransition (1 + (y.1 - m y.2) / δ y.2)
  let Q : ℝ × ℝ → ℝ := fun y => Real.smoothTransition (2 + (y.1 - m y.2) / δ y.2) * y.2
  let H : ℝ × ℝ → ℝ := fun y => μ y * (y.1 - m (Q y)) + m (Q y)
  have hq : ContDiff ℝ ∞ fun y : ℝ × ℝ => (y.1 - m y.2) / δ y.2 :=
    (contDiff_fst.sub (hm.comp contDiff_snd)).div (hδ.comp contDiff_snd) fun y => (hδ0 _).ne'
  have hQ : ContDiff ℝ ∞ Q :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.add hq)).mul contDiff_snd
  have hH : ContDiff ℝ ∞ H :=
    ((Real.smoothTransition.contDiff.comp (contDiff_const.add hq)).mul
      (contDiff_fst.sub (hm.comp hQ))).add (hm.comp hQ)
  have hright : ∀ c u, m u - δ u ≤ c → Q (c, u) = u := fun c u h => by
    have h1 : -1 ≤ (c - m u) / δ u := (le_div_iff₀ (hδ0 u)).2 (by linarith)
    show Real.smoothTransition (2 + (c - m u) / δ u) * u = u
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have hright' : ∀ c u, m u ≤ c → H (c, u) = c := fun c u h => by
    have h1 : 0 ≤ (c - m u) / δ u := div_nonneg (sub_nonneg.2 h) (hδ0 u).le
    show Real.smoothTransition (1 + (c - m u) / δ u) * (c - m (Q (c, u))) + m (Q (c, u)) = c
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, sub_add_cancel]
  have hleft : ∀ c u, c ≤ m u - δ u → H (c, u) = m (Q (c, u)) := fun c u h => by
    have h1 : (c - m u) / δ u ≤ -1 := (div_le_iff₀ (hδ0 u)).2 (by linarith)
    show Real.smoothTransition (1 + (c - m u) / δ u) * (c - m (Q (c, u))) + m (Q (c, u)) = _
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_add]
  have hleft' : ∀ c u, c ≤ a u → Q (c, u) = 0 := fun c u h => by
    have h1 : (c - m u) / δ u ≤ -2 := (div_le_iff₀ (hδ0 u)).2 (by
      show c - (a u + b u) / 2 ≤ -2 * ((b u - a u) / 4)
      linarith)
    show Real.smoothTransition (2 + (c - m u) / δ u) * u = 0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  have hbox : ∀ c u, c < b u → a (Q (c, u)) < H (c, u) ∧ H (c, u) < b (Q (c, u)) := fun c u h => by
    rcases le_total c (m u - δ u) with h1 | h1
    · rw [hleft c u h1]
      exact ⟨ham _, hmb _⟩
    · have h2 : a u < c := by
        have h3 : a u < m u - δ u := by
          show a u < (a u + b u) / 2 - (b u - a u) / 4
          linarith [hab u]
        exact h3.trans_le h1
      have h3 : H (c, u) = μ (c, u) * (c - m u) + m u := by
        show μ (c, u) * (c - m (Q (c, u))) + m (Q (c, u)) = _
        rw [hright c u h1]
      have h4 : μ (c, u) • c + (1 - μ (c, u)) • m u ∈ Ioo (a u) (b u) :=
        convex_Ioo (a u) (b u) ⟨h2, h⟩ ⟨ham u, hmb u⟩ (Real.smoothTransition.nonneg _)
          (sub_nonneg.2 (Real.smoothTransition.le_one _)) (add_sub_cancel _ _)
      rw [hright c u h1, h3, show μ (c, u) * (c - m u) + m u =
        μ (c, u) • c + (1 - μ (c, u)) • m u by simp only [smul_eq_mul]; ring]
      exact h4
  obtain ⟨p', hp'⟩ := exists_isPullback p (interval hm hb hmb) contDiff_fst contDiff_snd
    fun c u h1 h2 => ⟨(ham u).trans h1, h2⟩
  obtain ⟨q, hq⟩ := exists_isPullback p (interval hg hg1 fun u => lt_add_one _) hH hQ
    fun c u h1 h2 => hbox c u (h2.trans ((hga u).trans (hab u)))
  obtain ⟨q', hq'⟩ := exists_isPullback p (interval contDiff_const contDiff_const
    fun _ => zero_lt_one) (H := fun _ => m 0) (Q := fun _ => 0) contDiff_const contDiff_const
    fun c u _ _ => ⟨ham 0, hmb 0⟩
  have h1 : IsMovedTo (edgeValues k).functor p p' :=
    isMovedTo_of_isPullback (I := interval ha hb hab) (I' := interval hm hb hmb)
      (fun s => (ham _).le) (fun s => le_rfl) contDiff_fst contDiff_snd (fun c u h h' => ⟨h, h'⟩)
      (isPullback_self p ha hb hab (fun _ => rfl) fun _ => rfl) hp'
  have h2 : IsMovedTo (edgeValues k).functor q p' :=
    isMovedTo_of_isPullback (I := interval hg hg1 fun u => lt_add_one _)
      (I' := interval hm hb hmb) (fun s => by
        show g (s.1 1) ≤ m (s.1 1)
        linarith [hga (s.1 1), ham (s.1 1)]) (fun s => by
        show g (s.1 1) + 1 ≤ b (s.1 1)
        linarith [hga (s.1 1), hab (s.1 1)]) hH hQ (fun c u h h' => hbox c u h') hq
      (hp'.congr fun c u h _ => ⟨(hright' c u h.le).symm, (hright c u (by
        have h4 : m u < c := h
        linarith [hδ0 u])).symm⟩)
  have h3 : IsMovedTo (edgeValues k).functor q q' :=
    isMovedTo_of_isPullback (I := interval hg hg1 fun u => lt_add_one _)
      (I' := interval contDiff_const contDiff_const fun _ => zero_lt_one) (fun s => hg0 _)
      (fun s => by
        show g (s.1 1) + 1 ≤ 1
        linarith [hg0 (s.1 1)]) contDiff_const contDiff_const (fun c u h h' => ⟨ham 0, hmb 0⟩)
      (hq.congr fun c u _ h => by
        have h4 : c ≤ a u := (show c < g u + 1 from h).le.trans (hga u).le
        have h5 : c ≤ m u - δ u := h4.trans (by
          show a u ≤ (a u + b u) / 2 - (b u - a u) / 4
          linarith [hab u])
        rw [hleft c u h5, hleft' c u h4]
        exact ⟨rfl, rfl⟩) hq'
  refine ⟨((OneBord k).zeroSlice _⦋0⦌).δ 1 q', ?_⟩
  rw [← hq'.eq_σ zero_lt_one]
  exact .trans _ _ _ (.rel _ _ h1) (.trans _ _ _ (.symm _ _ (.rel _ _ h2)) (.rel _ _ h3))

end HigherBord.OneBord
