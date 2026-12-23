import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeTurn.Window
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.OrientationSign

/-!
# Two pictures glued along a face

When on a common face the coordinates of two pictures differ by a map that continues across the
bottom of the cone to a map turning the box upside down, the first picture and the second followed
by that map fit together near the middle of the box.  So they preserve the orientation together.

## Main definitions

* `Canon.CraneYetter.onSphere`: a map of space read on the sphere.

## Main results

* `Canon.CraneYetter.isTopologicallyOrientationPreservingAt_onSphere`: its sign is that of the map;
* `Canon.CraneYetter.UsedPicture.exists_glued_signs`: the two signs agree.
-/

open Set Function Filter Topology
open scoped Manifold

noncomputable section

namespace Canon.CraneYetter

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A map of space read on the sphere. -/
def onSphere (G : E → E) : SphereThree → SphereThree := toSphereThree ∘ G ∘ ofSphereThree

theorem onSphere_toSphereThree (G : E → E) (p : E) :
    onSphere G (toSphereThree p) = toSphereThree (G p) := by
  simp [onSphere, ofSphereThree_toSphereThree]

/-- The image of an open set of space is open in the sphere. -/
theorem isOpen_image_toSphereThree {W : Set E} (hW : IsOpen W) :
    IsOpen (toSphereThree '' W) := by
  have h : toSphereThree '' W = {northPole}ᶜ ∩ ofSphereThree ⁻¹' W := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨toSphereThree_ne_northPole p, by rwa [mem_preimage, ofSphereThree_toSphereThree]⟩
    · rintro ⟨hq, hp⟩
      exact ⟨_, hp, toSphereThree_ofSphereThree hq⟩
  rw [h]
  exact continuousOn_ofSphereThree.isOpen_inter_preimage isOpen_compl_singleton hW

theorem continuousOn_onSphere {G : E → E} {W : Set E} (hG : ContinuousOn G W) :
    ContinuousOn (onSphere G) (toSphereThree '' W) :=
  continuous_toSphereThree.comp_continuousOn (hG.comp
    (continuousOn_ofSphereThree.mono fun q hq => by
      obtain ⟨r, -, rfl⟩ := hq
      exact toSphereThree_ne_northPole r) fun q hq => by
    obtain ⟨r, hr, rfl⟩ := hq
    rwa [ofSphereThree_toSphereThree])

theorem injOn_onSphere {G : E → E} {W : Set E} (hG : InjOn G W) :
    InjOn (onSphere G) (toSphereThree '' W) := by
  rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩ h
  rw [onSphere_toSphereThree, onSphere_toSphereThree] at h
  rw [hG hr hr' (toSphereThree_injective h)]

/-- Read on the sphere a map of space has the sign it has in space: `s` is the standard orientation
or its opposite, `s'` the same of the sphere. -/
theorem isTopologicallyOrientationPreservingAt_onSphere {G : E → E} {W : Set E} (hW : IsOpen W)
    (hc : ContinuousOn G W) (hi : InjOn G W) {p : E} (hp : p ∈ W)
    {s : ManifoldOrientation (𝓡 3) E} {s' : ManifoldOrientation (𝓡 3) SphereThree}
    (hs : IsTopologicallyOrientationPreservingAt s s' toSphereThree (G p))
    (h : IsTopologicallyOrientationPreservingAt (standardOrientation 3) s G p) :
    IsTopologicallyOrientationPreservingAt (ManifoldOrientation.sphere 3) s' (onSphere G)
      (toSphereThree p) := by
  have hstd : IsTopologicallyOrientationPreserving (standardOrientation 3)
      (ManifoldOrientation.sphere 3) toSphereThree :=
    isTopologicallyOrientationPreserving_of_mdifferentiable
      (contMDiff_toSphereThree.mdifferentiable (by simp)) preservesOrientationAt_toSphereThree
  have h1 := (isTopologicallyOrientationPreservingAt_comp_iff hW hp hc hi isOpen_univ
    (mem_univ _) continuous_toSphereThree.continuousOn toSphereThree_injective.injOn h).2 hs
  refine (isTopologicallyOrientationPreservingAt_comp_iff (g := onSphere G) isOpen_univ
    (mem_univ p) continuous_toSphereThree.continuousOn toSphereThree_injective.injOn
    (isOpen_image_toSphereThree hW) (mem_image_of_mem _ hp) (continuousOn_onSphere hc)
    (injOn_onSphere hi) (hstd.at p)).1 (h1.congr (Eventually.of_forall fun q => ?_))
  simp [onSphere_toSphereThree]

variable {Y : ClosedOrientedManifold 3} {B B' : BlockArcs} {K K' : Set (Fin 5)}
  {J J' : Set (Fin 10)} {A A' : Set Y.carrier} {face face' : Fin 5 → Set Y.carrier}
  {coord coord' : Fin 5 → Y.carrier → ℂ × ℝ} {rim rim' : Fin 10 → Set Y.carrier}
  {angle angle' : Fin 10 → Y.carrier → Circle} {k l : Fin 5}

/-- **Two pictures glued along a face.**  If the coordinates of the second are those of the first
after `f`, and `G` undoes `f` on the bottom and turns the box upside down, then inside their parts
the first picture and the second after `G` preserve the orientation together. -/
theorem UsedPicture.exists_glued_signs (P : UsedPicture B K J A face coord rim angle)
    (P' : UsedPicture B' K' J' A' face' coord' rim' angle') (hA : IsCompact A) (hA' : IsCompact A')
    (hk : k ∈ K) (hl : l ∈ K') (hface : face k = face' l) (hsub : face k ⊆ A ∩ A')
    (hinter : ∀ y ∈ A ∩ A', ∃ k' ∈ K, y ∈ face k')
    (hnear : ∀ y ∈ face k, (∀ j ∈ J, y ∉ rim j) → A ∪ A' ∈ 𝓝 y)
    {f : ℂ × ℝ → ℂ × ℝ} (hcoord : ∀ y ∈ face k, coord' l y = f (coord k y))
    (hfmid : f (⟨0, Real.sqrt orthoSq⟩, -1) = (⟨0, Real.sqrt orthoSq⟩, -1))
    {G : E → E} (hGc : ContinuousOn G (window l)) (hGi : InjOn G (window l))
    (hGone : ∀ p, G p 1 = 2 * bottomHeight - p 1)
    (hGf : ∀ x : ℂ × ℝ, x.2 = -1 → 2 * orthoSq ≤ ‖x.1‖ →
      G (fingerPoint l (f x)) = fingerPoint k x) :
    ∃ a ∈ interior A, ∃ b ∈ interior A', ∃ q ∈ window l, P'.picture b = toSphereThree q ∧
      ContinuousAt (onSphere G ∘ P'.picture) b ∧
      ∀ (o : ManifoldOrientation (𝓡 3) Y.carrier) (o' : ManifoldOrientation (𝓡 3) SphereThree),
        IsTopologicallyOrientationPreservingAt o o' P.picture a ↔
          IsTopologicallyOrientationPreservingAt o o' (onSphere G ∘ P'.picture) b := by
  have : LocallyConnectedSpace Y.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y.carrier
  obtain ⟨y₀, hy₀, hc₀, he₀, hrim⟩ := P.exists_windowPoint hk
  have hy₀' : y₀ ∈ A' ∩ face' l := ⟨(hsub hy₀.2).2, hface ▸ hy₀.2⟩
  have he₀' : P'.picture y₀ = toSphereThree (windowPoint l) := by
    rw [P'.picture_face l hl y₀ hy₀', windowPoint, hcoord y₀ hy₀.2, hc₀, hfmid]
  -- the neighbourhood
  have hclosed : ∀ {R : Set Y.carrier} {f : Y.carrier → SphereThree} (i : Fin 5),
      IsCompact R → ContinuousOn f R → IsClosed (R ∩ f ⁻¹' (toSphereThree '' window i)ᶜ) :=
    fun i hR hf => hf.preimage_isClosed_of_isClosed hR.isClosed (isOpen_image_toSphereThree (isOpen_window i)).isClosed_compl
  set U₀ := interior (A ∪ A') ∩
    (A ∩ P.picture ⁻¹' (toSphereThree '' window k)ᶜ)ᶜ ∩
    (A' ∩ P'.picture ⁻¹' (toSphereThree '' window l)ᶜ)ᶜ with hU₀
  have hU₀o : IsOpen U₀ := (isOpen_interior.inter
    (hclosed k hA P.continuousOn_picture).isOpen_compl).inter
    (hclosed l hA' P'.continuousOn_picture).isOpen_compl
  have hy₀U : y₀ ∈ U₀ :=
    ⟨⟨mem_interior_iff_mem_nhds.2 (hnear y₀ hy₀.2 hrim),
      fun h => h.2 ⟨_, windowPoint_mem k, he₀.symm⟩⟩,
      fun h => h.2 ⟨_, windowPoint_mem l, he₀'.symm⟩⟩
  set U := connectedComponentIn U₀ y₀
  have hUo : IsOpen U := hU₀o.connectedComponentIn
  have hUc : IsPreconnected U := isPreconnected_connectedComponentIn
  have hUsub : U ⊆ U₀ := connectedComponentIn_subset _ _
  have hUn : U ∈ 𝓝 y₀ := hUo.mem_nhds (mem_connectedComponentIn hy₀U)
  have hboxA : ∀ y ∈ A ∩ U, ∃ p ∈ window k, P.picture y = toSphereThree p := fun y hy => by
    obtain ⟨p, hp, e⟩ := not_not.1 fun h => (hUsub hy.2).1.2 ⟨hy.1, h⟩
    exact ⟨p, hp, e.symm⟩
  have hboxA' : ∀ y ∈ A' ∩ U, ∃ p ∈ window l, P'.picture y = toSphereThree p := fun y hy => by
    obtain ⟨p, hp, e⟩ := not_not.1 fun h => (hUsub hy.2).2 ⟨hy.1, h⟩
    exact ⟨p, hp, e.symm⟩
  -- on the face the two maps are one
  have honface : ∀ y ∈ U, y ∈ face k → onSphere G (P'.picture y) = P.picture y := fun y hyU hyF => by
    obtain ⟨p, hp, he⟩ := hboxA y ⟨(hsub hyF).1, hyU⟩
    obtain ⟨-, hcp, -, hb, hn⟩ := P.of_mem_face hk hk ⟨(hsub hyF).1, hyF⟩ hp he
    obtain ⟨q, -, hqe⟩ := hboxA' y ⟨(hsub hyF).2, hyU⟩
    rw [P'.picture_face l hl y ⟨(hsub hyF).2, hface ▸ hyF⟩, onSphere_toSphereThree, he, ← hcp,
      hcoord y hyF, hGf _ hb hn]
  have hinterU : ∀ y ∈ A ∩ A' ∩ U, y ∈ face k := fun y ⟨hy, hyU⟩ => by
    obtain ⟨k', hk', hyk⟩ := hinter y hy
    obtain ⟨p, hp, he⟩ := hboxA y ⟨hy.1, hyU⟩
    obtain ⟨rfl, -⟩ := P.of_mem_face hk hk' ⟨hy.1, hyk⟩ hp he
    exact hyk
  have heq : EqOn P.picture (onSphere G ∘ P'.picture) (A ∩ A' ∩ U) := fun y hy =>
    (honface y hy.2 (hinterU y hy)).symm
  have hgi : InjOn (onSphere G ∘ P'.picture) (A' ∩ U) := fun y hy z hz h => by
    obtain ⟨p, hp, he⟩ := hboxA' y hy
    obtain ⟨q, hq, hqe⟩ := hboxA' z hz
    rw [comp_apply, comp_apply, he, hqe, onSphere_toSphereThree, onSphere_toSphereThree] at h
    refine P'.injOn_picture hy.1 hz.1 ?_
    rw [he, hqe, hGi hp hq (toSphereThree_injective h)]
  have hne : ∀ y ∈ A ∩ U, ∀ z ∈ A' ∩ U, P.picture y = (onSphere G ∘ P'.picture) z → y = z := by
    intro y hy z hz h
    obtain ⟨p, hp, he⟩ := hboxA y hy
    obtain ⟨q, hq, hqe⟩ := hboxA' z hz
    rw [comp_apply, he, hqe, onSphere_toSphereThree] at h
    have hpq := congrArg (fun r : E => r 1) (toSphereThree_injective h)
    simp only [hGone] at hpq
    have h1 := P.apply_le_bottomHeight hk hy.1 hp he
    have h2 := P'.apply_le_bottomHeight hl hz.1 hq hqe
    have hyF := P.mem_face_of_bottom hk hy.1 hp he (by linarith)
    have hyA' : y ∈ A' := (hsub hyF).2
    refine hgi ⟨hyA', hy.2⟩ hz ?_
    rw [comp_apply, comp_apply, honface y hy.2 hyF, hqe, onSphere_toSphereThree, he]
    exact h
  obtain ⟨a, ⟨haA, haU⟩, p, hp, hpe, hplt⟩ := P.exists_below hA hy₀.1 he₀ hUn
  have haA' : a ∉ A' := fun h => by
    have := P.of_mem_face hk hk ⟨haA, hinterU a ⟨⟨haA, h⟩, haU⟩⟩ hp hpe
    linarith [this.2.2.1]
  have ha : a ∈ interior A ∩ U := ⟨interior_maximal
    (fun y hy => ((interior_subset (hUsub hy.1).1.1)).resolve_right hy.2)
    (hUo.inter hA'.isClosed.isOpen_compl) ⟨haU, haA'⟩, haU⟩
  obtain ⟨b, ⟨hbA', hbU⟩, q, hq, hqe, hqlt⟩ := P'.exists_below hA' hy₀'.1 he₀' hUn
  have hbA : b ∉ A := fun h => by
    have hF := hinterU b ⟨⟨h, hbA'⟩, hbU⟩
    have := P'.of_mem_face hl hl ⟨hbA', hface ▸ hF⟩ hq hqe
    linarith [this.2.2.1]
  have hb : b ∈ interior A' ∩ U := ⟨interior_maximal
    (fun y hy => ((interior_subset (hUsub hy.1).1.1)).resolve_left hy.2)
    (hUo.inter hA.isClosed.isOpen_compl) ⟨hbU, hbA⟩, hbU⟩
  have hgc : ContinuousOn (onSphere G ∘ P'.picture) (A' ∩ U) :=
    (continuousOn_onSphere hGc).comp (P'.continuousOn_picture.mono inter_subset_left) fun y hy => by
      obtain ⟨r, hr, e⟩ := hboxA' y hy
      exact ⟨r, hr, e.symm⟩
  exact ⟨a, ha.1, b, hb.1, q, hq, hqe,
    (hgc.mono fun y (hy : y ∈ interior A' ∩ U) => ⟨interior_subset hy.1, hy.2⟩).continuousAt
      ((isOpen_interior.inter hUo).mem_nhds hb),
    fun o o' => isTopologicallyOrientationPreservingAt_iff_of_glue hUo hUc hA.isClosed
      hA'.isClosed (fun y hy => interior_subset (hUsub hy).1.1)
      (P.continuousOn_picture.mono inter_subset_left) hgc (P.injOn_picture.mono inter_subset_left)
      hgi heq hne ha hb⟩

end Canon.CraneYetter

end
