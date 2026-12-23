/-
The blocks of a pair of balls whose figure has the incidences of a tree.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.Assembly
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.FreeExtension
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.NodeChart
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Rigid
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The blocks of a pair of balls

When the figure of a pair of balls has the incidences of a tree of blocks and its trivalent nodes
are linked, it is that of the tree up to homeomorphisms of the two spheres and bands turned over.
So the pair is cut into the pairs of the blocks, each band of a block on a segment of a band of
the pair, affinely along and the same or opposite across.

## Main results

* `Canon.ShadowRow.BallPair.exists_withFigure`: a pair carried to another figure;
* `Canon.ShadowRow.BlockTree.exists_blocks`: the pairs of the blocks.
-/

open Set Metric Function Topology Relation OnePoint

noncomputable section

namespace Canon.ShadowRow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The sphere as the plane with a point at infinity. -/
def twoSphereHomeomorph : TwoSphere ≃ₜ OnePoint ℂ :=
  (onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])).symm

namespace RibbonFigure

variable {X : Type*} [TopologicalSpace X] {N B : Type*} (F : RibbonFigure X N B)

/-- The figure with some bands run backwards. -/
@[simps]
def turnBands (ρ : B → Bool) : RibbonFigure X N B where
  node := F.node
  band e := F.band e ∘ bandTurn (ρ e)
  ends e b := F.ends e (xor (ρ e) b)
  continuousOn_node := F.continuousOn_node
  injOn_node := F.injOn_node
  continuousOn_band e := (F.continuousOn_band e).comp (continuous_bandTurn _).continuousOn
    fun _ => bandTurn_mem
  injOn_band e x hx y hy h := by
    simpa using congrArg (bandTurn (ρ e))
      (F.injOn_band e (bandTurn_mem hx) (bandTurn_mem hy) h)
  disjoint_node := F.disjoint_node
  disjoint_band e f h := (F.disjoint_band h).mono
    (by rw [image_comp]; exact image_mono (image_subset_iff.2 fun _ => bandTurn_mem))
    (by rw [image_comp]; exact image_mono (image_subset_iff.2 fun _ => bandTurn_mem))
  band_end e b a ha := by
    rw [comp_apply, bandTurn_endTime]
    exact F.band_end e _ a ha
  band_node e n x hx h := by
    obtain ⟨b, hb, hn⟩ := F.band_node e n _ (bandTurn_mem hx) h
    refine ⟨xor (ρ e) b, ?_, by simpa using hn⟩
    have h := congrArg (fun y => (bandTurn (ρ e) y).1)
      (show bandTurn (ρ e) x = (endTime b, x.2) from Prod.ext hb rfl)
    simpa [bandTurn_endTime] using h

theorem image_openBand_flip (σ : B → Bool) (e : B) :
    (F.flip σ).band e '' openBand = F.band e '' openBand := by
  show (F.band e ∘ bandFlip (σ e)) '' openBand = _
  rw [image_comp]
  congr 1
  have hm : MapsTo (bandFlip (σ e)) openBand openBand := fun x hx => by
    obtain ⟨h₁, h₂, h₃⟩ := hx
    refine ⟨h₁, ?_⟩
    cases σ e
    · exact ⟨h₂, h₃⟩
    · exact ⟨neg_lt_neg h₃, show -x.2 < 1 by linarith⟩
  exact hm.image_subset.antisymm fun x hx => ⟨_, hm hx, bandFlip_bandFlip _ x⟩

theorem free_flip (σ : B → Bool) : (F.flip σ).free = F.free := by
  simp only [free, image_openBand_flip]
  rfl

theorem free_turnBands (ρ : B → Bool) : (F.turnBands ρ).free = F.free := by
  simp only [free, turnBands_node, turnBands_band, image_comp]
  congr 2
  refine iUnion_congr fun e => congrArg _ ?_
  have hm : MapsTo (bandTurn (ρ e)) openBand openBand := fun x hx =>
    ⟨(bandTurn_mem (openBand_subset hx)).1, hx.2⟩
  exact hm.image_subset.antisymm fun x hx => ⟨_, hm hx, bandTurn_bandTurn _ x⟩

end RibbonFigure

theorem bandTurn_bandPlace (r : Bool) (lo hi : ℝ) (σ : Bool) (p : ℝ × ℝ) :
    bandTurn r (bandPlace lo hi σ p) =
      bandPlace (cond r (1 - lo) lo) (cond r (1 - hi) hi) σ p := by
  cases r <;> simp [bandTurn, bandPlace]
  ring

theorem bandFlip_bandPlace (τ : Bool) (lo hi : ℝ) (σ : Bool) (p : ℝ × ℝ) :
    bandFlip τ (bandPlace lo hi σ p) = bandPlace lo hi (xor τ σ) p := by
  cases τ <;> cases σ <;> simp [bandFlip, bandPlace]

namespace BallPair

variable {Y : Type*} [TopologicalSpace Y] {N B : Type*}

/-- **Another figure**: homeomorphisms of the spheres that agree on the free part and carry nodes
onto nodes and bands to bands, turned over or not, give a pair with the same sides. -/
theorem exists_withFigure (P : BallPair Y N B) {F : RibbonFigure TwoSphere N B}
    (hF : IsClosed F.free) (H : Bool → TwoSphere ≃ₜ TwoSphere)
    (hfree : EqOn (H true) (H false) (P.figure true).free)
    (hnode : ∀ b n, H b '' ((P.figure b).node n '' ball 0 1) = F.node n '' ball 0 1)
    (σ : B → Bool)
    (hband : ∀ b e, ∀ p ∈ bandDomain,
      H b ((P.figure b).band e p) = F.band e (bandFlip (σ e) p)) :
    ∃ P' : BallPair Y N B, P'.figure = (fun _ => F) ∧ P'.side = P.side ∧
      ∀ b y, P'.toBall b y = radialHomeomorph (H b) (P.toBall b y) := by
  have hH : ∀ b, H b '' (P.figure b).free = F.free := fun b => by
    rw [RibbonFigure.free, RibbonFigure.free, (H b).image_compl, image_union, image_iUnion,
      image_iUnion]
    congr 2
    · exact iUnion_congr fun n => hnode b n
    · refine iUnion_congr fun e => ?_
      rw [← F.image_openBand_flip σ, ← image_comp]
      exact image_congr fun p hp => hband b e p (RibbonFigure.openBand_subset hp)
  have hmem : ∀ b (x : E3), radialHomeomorph (H b) x ∈ Subtype.val '' F.free ↔
      x ∈ Subtype.val '' (P.figure b).free := fun b x => by
    rw [← hH b]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, e⟩
      exact ⟨s, hs, (radialHomeomorph (H b)).injective ((radialHomeomorph_coe _ s).trans e)⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, mem_image_of_mem _ hs, (radialHomeomorph_coe _ s).symm⟩
  have hball : ∀ b (x : E3), radialHomeomorph (H b) x ∈ closedBall (0 : E3) 1 ↔
      x ∈ closedBall (0 : E3) 1 := fun b x => by simp
  refine ⟨{
    side := P.side
    toBall := fun b y => radialHomeomorph (H b) (P.toBall b y)
    figure := fun _ => F
    isCompact_side := P.isCompact_side
    continuousOn_toBall := fun b =>
      (radialHomeomorph (H b)).continuous.comp_continuousOn (P.continuousOn_toBall b)
    bijOn_toBall := fun b => ⟨fun y hy => (hball b _).2 ((P.bijOn_toBall b).mapsTo hy),
      (radialHomeomorph (H b)).injective.comp_injOn (P.bijOn_toBall b).injOn, fun x hx => by
        obtain ⟨y, hy, e⟩ := (P.bijOn_toBall b).surjOn
          (show (radialHomeomorph (H b)).symm x ∈ closedBall (0 : E3) 1 from
            (hball b _).1 (by simpa using hx))
        exact ⟨y, hy, by simp [e]⟩⟩
    free_eq := rfl
    isClosed_free := hF
    ends_eq := rfl
    band_side := fun _ _ _ _ => rfl
    mem_other_iff := fun b y hy => by rw [hmem, P.mem_other_iff b y hy]
    toBall_eq := fun y hy => ?_ }, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨s, hs, e⟩ := (P.mem_other_iff false y hy.2).1 hy.1
  rw [P.toBall_eq y hy, ← e, radialHomeomorph_coe, radialHomeomorph_coe,
    hfree (P.free_eq.symm ▸ hs)]

end BallPair

namespace BlockTree

variable {ι : Type} {Node Band : ι → Type} {G : ∀ i, RibbonFigure TwoSphere (Node i) (Band i)}
  {T : BlockTree G} {S : Finset ι} {N B : Type} {outer : N → Σ k, Node k}
  {label : (Σ k, Band k) → B} {F : RibbonFigure TwoSphere N B} {piece : ι → E3 → E3}

/-- Bands of the figure of a tree may be run backwards. -/
theorem IsAssembly.turnBands (hA : T.IsAssembly S outer label F piece) (ρ : B → Bool) :
    T.IsAssembly S outer label (F.turnBands ρ) piece := by
  refine ⟨hA.outer_mem, ?_, fun β => ?_, hA.continuousOn_piece, hA.injOn_piece, hA.cover,
    hA.eq_imp, hA.join, hA.norm_eq_one_iff, hA.node_eq, fun x hx => ?_, fun β p hp => ?_,
    fun i hi x hx => ?_⟩
  · rw [F.free_turnBands]
    exact hA.isClosed_free
  · cases h : ρ β <;> simp [h, hA.ends_ne, (hA.ends_ne β).symm]
  · obtain ⟨lo, hi, σ, hne, hlo, hhi, hp⟩ := hA.band_eq x hx
    refine ⟨cond (ρ (label x)) (1 - lo) lo, cond (ρ (label x)) (1 - hi) hi, σ, ?_, ?_, ?_,
      fun p hp' => ?_⟩
    · cases ρ (label x) <;> simpa using hne
    · cases ρ (label x) <;> simp [hlo.1, hlo.2]
    · cases ρ (label x) <;> simp [hhi.1, hhi.2]
    · rw [hp p hp', RibbonFigure.turnBands_band, comp_apply, ← bandTurn_bandPlace,
        bandTurn_bandTurn]
  · rw [RibbonFigure.turnBands_band, comp_apply]
    exact hA.band_surj β _ (bandTurn_mem hp)
  · rw [F.free_turnBands]
    exact hA.mem_free_iff i hi x hx

/-- The figure of a tree leaves out a point. -/
theorem IsAssembly.support_ne_univ (hA : T.IsAssembly S outer label F piece)
    (hroot : T.root ∈ S) (hG : (G T.root).support ≠ univ) : F.support ≠ univ := by
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 hG
  have hoff : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, (x : E3) ≠ (G T.root).node k z := fun k z hz e =>
    hx (Subtype.ext e ▸ (G T.root).node_mem_support (ball_subset_closedBall hz))
  have hxb : (x : E3) ∈ closedBall (0 : E3) 1 := sphere_subset_closedBall x.2
  have h1 : ‖piece T.root x‖ = 1 := (hA.norm_eq_one_iff _ hroot _ hxb).2
    ⟨mem_sphere_zero_iff_norm.1 x.2, fun k _ w hw => hoff k w hw⟩
  refine (ne_univ_iff_exists_notMem _).2
    ⟨⟨piece T.root x, mem_sphere_zero_iff_norm.2 h1⟩, ?_⟩
  rintro (h | h) <;> obtain ⟨n, p, hp, e⟩ := mem_iUnion.1 h
  · have e' : piece T.root x = F.node n p := (congrArg Subtype.val e).symm
    obtain ⟨h₁, h₂⟩ := hA.eq_of_piece_eq_node hroot hxb hp e'
    revert h₂
    generalize outer n = u at h₁ ⊢
    obtain ⟨j, k⟩ := u
    dsimp only at h₁
    subst h₁
    exact fun h₂ => hx (Subtype.ext h₂ ▸ (G T.root).node_mem_support hp)
  · obtain ⟨⟨j, f⟩, hj, -, q, hq, hq'⟩ := hA.band_surj n p hp
    have e' : piece j ((G j).band f q) = piece T.root x :=
      hq'.trans (congrArg Subtype.val e)
    by_cases hjr : j = T.root
    · subst hjr
      exact hx (Subtype.ext (hA.injOn_piece _ hroot (sphere_subset_closedBall
        ((G _).band f q).2) hxb e') ▸ (G T.root).band_mem_support hq)
    · obtain ⟨k, -, hk, w, hw, ⟨-, hk', -, -⟩ | ⟨hk₁, -, hxw, -⟩⟩ :=
        hA.eq_imp j hj _ hroot hjr _ (sphere_subset_closedBall ((G j).band f q).2) _ hxb e'
      · exact hk hk'.symm
      · revert hxw
        unfold upNode
        generalize (T.joint k hk).node₁ = m
        revert m
        rw [← hk₁]
        exact fun m hxw => hx (Subtype.ext hxw ▸ (G T.root).node_mem_support hw)

variable {Y : Type*} [TopologicalSpace Y]

/-- **The blocks of a pair**: a pair of balls with the incidences of a tree, trivalent nodes
linked, is cut into pairs of the blocks, after a turn of some bands across. -/
theorem exists_blocks [T2Space Y] [Finite N] [Finite B] [∀ i, Nonempty (Band i)]
    (hS : T.IsRooted S) (hN : BijOn outer univ (T.outerNodes S))
    (hB : BijOn label (T.topBands S) univ) (hlabel : T.IsPathLabel S label)
    (hG : (G T.root).support ≠ univ) (P : BallPair Y N B)
    (hloop : ∀ β, (P.figure true).ends β false ≠ (P.figure true).ends β true)
    (hinc : ∀ n β, (∃ c, (P.figure true).ends β c = n) ↔
      ∃ e, (∃ b, (G (outer n).1).ends e b = (outer n).2) ∧ label ⟨_, e⟩ = β)
    (hconn : (P.figure true).Connected) (hsupp : (P.figure true).support ≠ univ)
    (hsides : ∀ n, ∀ x ∈ (P.figure true).free,
      (x ∈ (P.figure true).node n '' closedBall 0 1 ↔
        x ∈ (P.figure false).node n '' closedBall 0 1))
    (hval : ∀ n, ((P.figure true).endsAt n).ncard ≤ 3)
    (hlink : ∀ u v, ((P.figure true).endsAt u).ncard = 3 → ((P.figure true).endsAt v).ncard = 3 →
      ReflTransGen (P.figure true).Linked u v) :
    ∃ (F : RibbonFigure TwoSphere N B) (piece : ι → E3 → E3) (σ : B → Bool) (P' : BallPair Y N B)
      (H : Bool → TwoSphere ≃ₜ TwoSphere),
      T.IsAssembly S outer label F piece ∧ P'.figure = (fun _ => F) ∧ P'.side = P.side ∧
        (∀ b y, P'.toBall b y = radialHomeomorph (H b) (P.toBall b y)) ∧
        (∀ b n, H b '' ((P.figure b).node n '' closedBall 0 1) = F.node n '' closedBall 0 1) ∧
        ∀ b e, ∀ p ∈ bandDomain, H b ((P.figure b).band e p) = F.band e (bandFlip (σ e) p) := by
  classical
  obtain ⟨F₀, piece, hA₀⟩ := exists_assembly hS hN hB hlabel
  let ρ : B → Bool := fun β => decide (F₀.ends β false ≠ (P.figure true).ends β false)
  set F := F₀.turnBands ρ with hF
  have hA : T.IsAssembly S outer label F piece := hA₀.turnBands ρ
  have hends : F.ends = (P.figure true).ends := by
    funext β c
    have hiff : ∀ n, (∃ b, F₀.ends β b = n) ↔ ∃ b, (P.figure true).ends β b = n :=
      fun n => hA₀.exists_ends_eq_iff.trans (hinc n β).symm
    obtain ⟨b₀, h₀⟩ := (hiff _).2 ⟨false, rfl⟩
    obtain ⟨b₁, h₁⟩ := (hiff _).2 ⟨true, rfl⟩
    have hne : b₀ ≠ b₁ := fun e => hloop β (h₀.symm.trans (e ▸ h₁))
    have hρ : ρ β = b₀ := by
      cases b₀
      · simp [ρ, h₀]
      · have h : F₀.ends β false ≠ (P.figure true).ends β false :=
          fun e => hA₀.ends_ne β (e.trans h₀.symm)
        simp [ρ, h]
    rw [hF, RibbonFigure.turnBands_ends, hρ]
    cases c <;> cases b₀ <;> cases b₁ <;> simp_all
  have hFsupp : F.support ≠ univ := hA.support_ne_univ hS.1 hG
  obtain ⟨σ, H₁, hH₁n, hH₁b⟩ := (P.figure true).exists_homeomorph_of_linked twoSphereHomeomorph
    twoSphereHomeomorph F hconn hsupp hFsupp hends hval hlink
  have hball : ∀ (H : TwoSphere ≃ₜ TwoSphere) (K K' : RibbonFigure TwoSphere N B) n,
      H '' (K.node n '' closedBall 0 1) = K'.node n '' closedBall 0 1 →
        H '' (K.node n '' ball 0 1) = K'.node n '' ball 0 1 := by
    intro H K K' n h
    rw [K.image_ball, K'.image_ball, Homeomorph.image_interior, h]
  have himg : H₁ '' (P.figure true).free = F.free := by
    rw [RibbonFigure.free, RibbonFigure.free, H₁.image_compl, image_union, image_iUnion,
      image_iUnion]
    congr 2
    · exact iUnion_congr fun n => hball _ _ _ n (hH₁n n)
    · refine iUnion_congr fun e => ?_
      rw [← F.image_openBand_flip σ, ← image_comp]
      exact image_congr fun p hp => hH₁b e p (RibbonFigure.openBand_subset hp)
  have : Nonempty TwoSphere := ⟨twoSphereHomeomorph.symm ∞⟩
  obtain ⟨H₀, hH₀, hH₀n, hH₀b⟩ := (P.figure false).exists_homeomorph_of_free (F.flip σ)
    (P.free_eq ▸ P.isClosed_free) (k := H₁) (show F.ends = _ by rw [hends, P.ends_eq])
    H₁.continuous.continuousOn
    (by rw [F.free_flip, ← himg, ← P.free_eq]; exact H₁.injective.injOn.bijOn_image)
    (fun e p hp h => by rw [← P.band_side e p hp h, hH₁b e p hp]; rfl)
    (fun n x hx => by
      show _ ↔ H₁ x ∈ F.node n '' closedBall 0 1
      rw [← hsides n x (P.free_eq.symm ▸ hx), ← hH₁n n]
      exact (H₁.injective.mem_set_image).symm)
  let H : Bool → TwoSphere ≃ₜ TwoSphere := fun b => cond b H₁ H₀
  have hHn : ∀ b n, H b '' ((P.figure b).node n '' closedBall 0 1) =
      F.node n '' closedBall 0 1 := by
    intro b n
    cases b
    exacts [hH₀n n, hH₁n n]
  have hHb : ∀ b e, ∀ p ∈ bandDomain,
      H b ((P.figure b).band e p) = F.band e (bandFlip (σ e) p) := by
    intro b e p hp
    cases b
    exacts [hH₀b e p hp, hH₁b e p hp]
  obtain ⟨P', hP'F, hP's, hP't⟩ := P.exists_withFigure hA.isClosed_free H
    (fun x hx => (hH₀ (P.free_eq ▸ hx)).symm)
    (fun b n => hball _ _ _ n (hHn b n)) σ hHb
  exact ⟨F, piece, σ, P', H, hA, hP'F, hP's, hP't, hHn, hHb⟩

end BlockTree

end Canon.ShadowRow

end
