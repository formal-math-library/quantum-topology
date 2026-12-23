/-
A bounded class for two tori of a level.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ListClass
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ChartFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.LevelTori
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.PairBound

/-!
# The class of a pair of tori

On a level with more than one torus whose group is not commutative, given as a listed complex with
its frontier a sublist, an integral cocycle bounded in the number of labels gives a map to the
circle that is one on all tori but two given ones, winds trivially along the fibre and has no lift
on either of the two.  For two tori the class is combined from two bounded ones, which are bounded
on the fibre as the group has short relators and its base negative Euler characteristic.

## Main results

* `LowDimensionalTopology.Tower.exists_bounded_pairClass`: the class.
-/

open Set Topology Real
open scoped unitInterval
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (walkVal labelPoint faceSet mem_faceSet mem_tetrahedraSpace
  convex_faceSet faceSet_subset)
open LowDimensionalTopology.ListedGroup
open LowDimensionalTopology.SeifertBordered
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A map with a lift on a set does not wind along the loops of the set. -/
theorem circleHom_eq_one_of_lift {M : Type*} [TopologicalSpace M] (f : C(M, Circle)) {x : M}
    (γ : Path x x) {s : Set M} (hγ : ∀ u, γ u ∈ s) {θ : M → ℝ} (hθ : ContinuousOn θ s)
    (he : ∀ z ∈ s, Circle.exp (θ z) = f z) : circleHom f x (fromPath (qmk γ)) = 1 := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map f.continuous)
    ⟨fun u => θ (γ u), hθ.comp_continuous γ.continuous hγ⟩ (fun u => he _ (hγ u)) 0).2 ?_
  simp

/-- The bound of the class of a pair for labels up to `n`. -/
def pairClassBound (n : ℕ) : ℕ :=
  let B := cramerBound ((n + 1) * (n + 1)) 3
  let M := (2 * (n + 1) + 1) * B
  B + 2 * (2 * M * ((n + 1) * (n + 1) * (2 * ((n + 3) * M) + 1))) * B

variable {c : ℕ × List (List ℕ)}

/-- The rational cochains that have a potential on a sublist. -/
def potentialCochains (c : ℕ × List (List ℕ)) (L : List (List ℕ)) :
    Submodule ℚ (ℕ → ℕ → ℚ) where
  carrier := {y | ∃ f : ℕ → ℚ, ∀ u v, SameMember (c.1, L) u v → y u v = f v - f u}
  add_mem' := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f + g, fun u v h => by
    simp only [Pi.add_apply, hf u v h, hg u v h]
    ring⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := fun q _ ⟨f, hf⟩ => ⟨q • f, fun u v h => by
    simp only [Pi.smul_apply, smul_eq_mul, hf u v h]
    ring⟩

/-- An integral cochain with a rational potential sums to zero along closed walks. -/
theorem cocycleWalkSum_eq_zero_of_mem {L : List (List ℕ)} {z : ℕ → ℕ → ℤ}
    (hz : (fun u v => (z u v : ℚ)) ∈ potentialCochains c L) {a : ℕ} {l : List ℕ}
    (hl : isWalk (c.1, L) a a l) : cocycleWalkSum z l = 0 := by
  obtain ⟨f, hf⟩ := hz
  have hcast : ∀ l : List ℕ, ((cocycleWalkSum z l : ℤ) : ℚ) =
      cocycleWalkSum (fun u v => (z u v : ℚ)) l :=
    fun l => by
    induction l with
    | nil => simp [cocycleWalkSum]
    | cons x t ih =>
      cases t with
      | nil => simp [cocycleWalkSum]
      | cons y r => simp only [cocycleWalkSum, Int.cast_add, ih]
  have h := walkSum_eq_sub (c := (c.1, L)) hf hl
  rw [← hcast, sub_self] at h
  exact_mod_cast h

/-- The winding of the map of a cocycle is the inverse of its value. -/
theorem circleHom_eq_cocycleHom {z : ℕ → ℕ → ℤ} (hz : IsListCocycle c z)
    {G : C(tetrahedraSpace c, Circle)} (hG : IsCocycleMap c z G) {a : ℕ} (ha : SameMember c a a)
    (q : FundamentalGroup (tetrahedraSpace c) (labelVertex ha)) :
    circleHom G _ q = (cocycleHom hz (loopValue ha q))⁻¹ := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨l, -, hlv, hlG⟩ := exists_walk_winding (c := c) (L := c.2)
    (fun m hm => ⟨m, hm, List.Subset.refl m⟩) ha γ
  rw [loopValue_mk, map_inv, inv_inv, hlv, cocycleHom_walkVal]
  exact hlG z G hz hG

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}

/-- **A bounded class for a pair of tori.** -/
theorem exists_bounded_pairClass (hX : IsSeifertLevel t X h) (hne : ¬ IsConnected (frontier X))
    (hcomm : ∃ (x : X) (a b : FundamentalGroup X x), ¬ Commute a b)
    (e : tetrahedraSpace c ≃ₜ X) {L : List (List ℕ)} (hL : ∀ m ∈ L, m ∈ c.2)
    (hLF : ∀ u, (e u : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ↔ u.1 ∈ tetrahedraSpace (c.1, L))
    {xa xb : EuclideanSpace ℝ (Fin 3)} (hxa : xa ∈ frontier X) (hxb : xb ∈ frontier X)
    (hab : connectedComponentIn (frontier X) xa ≠ connectedComponentIn (frontier X) xb) :
    ∃ (z : ℕ → ℕ → ℤ) (G : C(tetrahedraSpace c, Circle)),
      IsListCocycle c z ∧ IsCocycleMap c z G ∧ (∀ u v, (z u v).natAbs ≤ pairClassBound c.1) ∧
      (∀ u, (e u : EuclideanSpace ℝ (Fin 3)) ∈
          frontier X \ (connectedComponentIn (frontier X) xa ∪
            connectedComponentIn (frontier X) xb) → G u = 1) ∧
      (∀ x : X, circleHom (G.comp (e.symm : C(X, tetrahedraSpace c))) x (h x) = 1) ∧
      ∀ y, y = xa ∨ y = xb → ¬ ∃ θ : X → ℝ,
        ContinuousOn θ {x : X | x.1 ∈ connectedComponentIn (frontier X) y} ∧
        ∀ x : X, x.1 ∈ connectedComponentIn (frontier X) y → Circle.exp (θ x) = G (e.symm x) := by
  classical
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hX.isConnected
  have := hX.isManifold.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace (tetrahedraSpace c) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  -- a base label
  obtain ⟨a₀, ha₀⟩ : ∃ a, SameMember c a a := by
    obtain ⟨m, hm, hs, h0⟩ := mem_tetrahedraSpace.1 (e.symm ⟨xa, hX.polyhedron.isCompact.isClosed
      |>.frontier_subset hxa⟩).2
    obtain ⟨o, ho⟩ : ∃ o : Fin (c.1 + 1), (o : ℕ) ∈ m := by
      by_contra! hno
      simpa [fun i => h0 i (hno i)] using hs.2
    exact ⟨o, Nat.lt_succ_iff.1 o.isLt, Nat.lt_succ_iff.1 o.isLt, m, hm, ho, ho⟩
  set x₀ : X := e (labelVertex ha₀) with hx₀
  obtain ⟨r, n, α, β, φ, E, hn, hα, hco, hφ, hd, hfr, hcomp, hcover, hper, i₀, j₀, hi₀, -, hij⟩ :=
    exists_levelTori hX hne x₀
  obtain ⟨ja, hja⟩ := hcover xa hxa
  obtain ⟨jb, hjb⟩ := hcover xb hxb
  have hCj : ∀ {y j}, y ∈ Subtype.val '' range (φ j) →
      connectedComponentIn (frontier X) y = Subtype.val '' range (φ j) := fun {y j} hy => by
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hy
    exact hcomp j a
  have hjab : ja ≠ jb := fun he => hab (by rw [hCj hja, hCj hjb, he])
  let ψ : C(tetrahedraSpace c, Circle) → (BorderedGroup true 0 n α β →* Multiplicative ℤ) :=
    fun G => (circleHom (G.comp (e.symm : C(X, tetrahedraSpace c))) x₀).comp E.symm.toMonoidHom
  -- the sublists of the tori
  have hsub : ∀ P : List ℕ → Bool, ∀ m ∈ L.filter P, ∃ M ∈ c.2, m ⊆ M := fun P m hm =>
    ⟨m, hL m (List.mem_filter.1 hm).1, List.Subset.refl m⟩
  let part : Set (EuclideanSpace ℝ (Fin 3)) → List (List ℕ) := fun S =>
    L.filter fun m => decide (∀ u : tetrahedraSpace c, u.1 ∈ faceSet c.1 m →
      (e u : EuclideanSpace ℝ (Fin 3)) ∈ S)
  have hmem : ∀ S (u : tetrahedraSpace c), u.1 ∈ tetrahedraSpace (c.1, part S) →
      (e u : EuclideanSpace ℝ (Fin 3)) ∈ S := fun S u hu => by
    obtain ⟨m, hm, hs, h0⟩ := mem_tetrahedraSpace.1 hu
    exact of_decide_eq_true (List.mem_filter.1 hm).2 u (mem_faceSet.2 ⟨hs, h0⟩)
  -- a member through a point of the frontier stays in its component
  have hface : ∀ (u : tetrahedraSpace c), (e u : EuclideanSpace ℝ (Fin 3)) ∈ frontier X →
      ∃ m ∈ L, u.1 ∈ faceSet c.1 m ∧ ∀ v : tetrahedraSpace c, v.1 ∈ faceSet c.1 m →
        (e v : EuclideanSpace ℝ (Fin 3)) ∈
          connectedComponentIn (frontier X) (e u : EuclideanSpace ℝ (Fin 3)) := fun u hu => by
    obtain ⟨m, hm, hs, h0⟩ := mem_tetrahedraSpace.1 ((hLF u).1 hu)
    refine ⟨m, hm, mem_faceSet.2 ⟨hs, h0⟩, fun v hv => ?_⟩
    let seg : Path u v := {
      toFun := fun s => ⟨(1 - (s : ℝ)) • u.1 + (s : ℝ) • v.1,
        faceSet_subset (hL m hm) (List.Subset.refl m) (convex_faceSet c.1 m
          (mem_faceSet.2 ⟨hs, h0⟩) hv (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _))⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
    refine (isPreconnected_range ((continuous_subtype_val.comp e.continuous).comp
      seg.continuous)).subset_connectedComponentIn ⟨0, by simp⟩ ?_ ⟨1, by simp⟩
    rintro _ ⟨s, rfl⟩
    exact (hLF _).2 (faceSet_subset (c := (c.1, L)) hm (List.Subset.refl m)
      (convex_faceSet c.1 m (mem_faceSet.2 ⟨hs, h0⟩) hv (sub_nonneg.2 s.2.2) s.2.1
        (sub_add_cancel _ _)))
  have hcov : ∀ S, (∀ y ∈ S, connectedComponentIn (frontier X) y ⊆ S) → S ⊆ frontier X →
      ∀ u : tetrahedraSpace c, (e u : EuclideanSpace ℝ (Fin 3)) ∈ S →
        u.1 ∈ tetrahedraSpace (c.1, part S) := fun S hS hSF u hu => by
    obtain ⟨m, hm, hum, hv⟩ := hface u (hSF hu)
    exact faceSet_subset (c := (c.1, part S))
      (List.mem_filter.2 ⟨hm, decide_eq_true fun v hvm => hS _ hu (hv v hvm)⟩)
      (List.Subset.refl m) hum
  set Sa : Fin n → Set (EuclideanSpace ℝ (Fin 3)) := fun j => Subtype.val '' range (φ j)
  have hSa : ∀ j, ∀ y ∈ Sa j, connectedComponentIn (frontier X) y ⊆ Sa j :=
    fun j y hy => (hCj hy).le
  -- a label on each torus
  have hlab : ∀ j, ∃ b, SameMember (c.1, part (Sa j)) b b := fun j => by
    obtain ⟨a⟩ : Nonempty (Circle × Circle) := inferInstance
    set u := e.symm (φ j a)
    have hu := hcov _ (hSa j) (hfr j) u ⟨_, mem_range_self a, by simp [u]⟩
    obtain ⟨m, hm, hs, h0⟩ := mem_tetrahedraSpace.1 hu
    obtain ⟨o, ho⟩ : ∃ o : Fin (c.1 + 1), (o : ℕ) ∈ m := by
      by_contra! hno
      simpa [fun i => h0 i (hno i)] using hs.2
    exact ⟨o, Nat.lt_succ_iff.1 o.isLt, Nat.lt_succ_iff.1 o.isLt, m, hm, ho, ho⟩
  -- (A) peripheral classes are walk sums
  have hA : ∀ j, ∀ g ∈ (peripheralSubgroup j : Subgroup (BorderedGroup true 0 n α β)),
      ∃ a l, isWalk (c.1, part (Sa j)) a a l ∧ ∀ z G, IsListCocycle c z → IsCocycleMap c z G →
        ψ G g = Multiplicative.ofAdd (cocycleWalkSum z l) := fun j g hg => by
    obtain ⟨b, hb⟩ := hlab j
    let i : C(tetrahedraSpace (c.1, part (Sa j)), tetrahedraSpace c) :=
      ⟨inclusion (tetrahedraSpace_subset (c := c) (L := part (Sa j)) (hsub _)),
        continuous_inclusion _⟩
    obtain ⟨_, ⟨a, rfl⟩, hab'⟩ := hmem (Sa j) (i (labelVertex hb)) (labelVertex hb).2
    obtain ⟨v, hv⟩ := exists_torus_loop (hper j) hg a
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
    have hγm : ∀ s, (e.symm (φ j (γ s))).1 ∈ tetrahedraSpace (c.1, part (Sa j)) := fun s =>
      hcov _ (hSa j) (hfr j) _ ⟨_, mem_range_self (γ s), by simp⟩
    have hbase : (e.symm (φ j a)).1 = (labelVertex hb).1 :=
      congrArg Subtype.val (e.symm_apply_eq.2 (Subtype.ext hab'))
    let δ : Path (labelVertex hb) (labelVertex hb) := {
      toFun := fun s => ⟨(e.symm (φ j (γ s))).1, hγm s⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simpa using hbase)
      target' := Subtype.ext (by simpa using hbase) }
    obtain ⟨l, hl, -, hlG⟩ := exists_walk_winding (c := c) (L := part (Sa j)) (hsub _) hb δ
    refine ⟨b, l, hl, fun z G hz hG => ?_⟩
    refine ((hv (G.comp (e.symm : C(X, tetrahedraSpace c)))).symm.trans
      (circleHom_eq_of_values _ _ γ δ fun s => ?_)).trans (hlG z G hz hG)
    exact congrArg G (Subtype.ext rfl)
  -- (B) closed walks on the frontier are peripheral classes
  have hB : ∀ P a l, isWalk (c.1, L.filter P) a a l → ∃ j, ∃ g ∈
      (peripheralSubgroup j : Subgroup (BorderedGroup true 0 n α β)),
      (∀ hm : SameMember (c.1, L.filter P) a a, (e ⟨(labelVertex hm).1,
        tetrahedraSpace_subset (c := c) (hsub P) (labelVertex hm).2⟩).1 ∈ Sa j) ∧
      ∀ z G, IsListCocycle c z → IsCocycleMap c z G →
        Multiplicative.ofAdd (cocycleWalkSum z l) = ψ G g := fun P a l hl => by
    have hm := sameMember_left hl
    let i : C(tetrahedraSpace (c.1, L.filter P), tetrahedraSpace c) :=
      ⟨inclusion (tetrahedraSpace_subset (c := c) (L := L.filter P) (hsub P)),
        continuous_inclusion _⟩
    obtain ⟨γ, hγ⟩ := exists_path_of_walk hl hm hm
    have hγF : ∀ s, (e (i (γ s)) : EuclideanSpace ℝ (Fin 3)) ∈ frontier X := fun s =>
      (hLF _).2 (tetrahedraSpace_subset (c := (c.1, L))
        (fun m hm => ⟨m, (List.mem_filter.1 hm).1, List.Subset.refl m⟩) (γ s).2)
    obtain ⟨j, hj⟩ := hcover _ (hγF 0)
    have hrange : ∀ s, e (i (γ s)) ∈ range (φ j) := fun s => by
      obtain ⟨w, hw, hwe⟩ := (hCj hj).subset
        ((isPreconnected_range ((continuous_subtype_val.comp (e.continuous.comp i.continuous)).comp
          γ.continuous)).subset_connectedComponentIn ⟨0, rfl⟩
          (by rintro _ ⟨u, rfl⟩; exact hγF u) ⟨s, rfl⟩)
      rwa [← (Subtype.ext hwe : w = e (i (γ s)))]
    let ι := (hφ j).isEmbedding.toHomeomorph
    let δ : Path (ι.symm ⟨_, hrange 0⟩) (ι.symm ⟨_, hrange 0⟩) := {
      toFun := fun s => ι.symm ⟨_, hrange s⟩
      continuous_toFun := ι.symm.continuous.comp
        (((e.continuous.comp i.continuous).comp γ.continuous).subtype_mk _)
      source' := rfl
      target' := by congr 1; exact Subtype.ext (by simp) }
    obtain ⟨g, hg, hgG⟩ := exists_peripheral_class (hper j) (fromPath (qmk δ))
    refine ⟨j, g, hg, fun hm' => ?_, fun z G hz hG => ?_⟩
    · convert hj using 3
      exact Subtype.ext (congrArg Subtype.val γ.source).symm
    obtain ⟨l', -, hlv', hlG⟩ := exists_walk_winding (c := c) (L := L.filter P) (hsub P) hm γ
    have hzL : IsListCocycle (c.1, L.filter P) z := fun m hm =>
      hz m (hL m (List.mem_filter.1 hm).1)
    have hsum : cocycleWalkSum z l = cocycleWalkSum z l' := by
      have hv := congrArg (cocycleHom hzL) (hγ.symm.trans hlv')
      rwa [cocycleHom_walkVal, cocycleHom_walkVal, Multiplicative.ofAdd.injective.eq_iff] at hv
    rw [hsum, ← hlG z G hz hG]
    refine (circleHom_eq_of_values (G.comp i) ((G.comp (e.symm : C(X, tetrahedraSpace c))).comp
      (φ j)) γ δ fun s => ?_).trans (hgG _).symm
    show G _ = G (e.symm (φ j (δ s)))
    rw [show φ j (δ s) = e (i (γ s)) from
      congrArg Subtype.val (ι.apply_symm_apply ⟨_, hrange s⟩), e.symm_apply_apply]
  -- (C) cocycle maps and their classes
  let Lo := part (frontier X \ (Sa ja ∪ Sa jb))
  let U := potentialCochains c (part (Sa ja))
  have hUsupp : ∀ (V : Submodule ℚ (ℕ → ℕ → ℚ)), U ≤ V → ∀ y y' : ℕ → ℕ → ℚ, y ∈ V →
      (∀ u v, u ≤ c.1 → v ≤ c.1 → y u v = y' u v) → y' ∈ V := fun V hV y y' hy hyy' => by
    rw [show y' = y + (y' - y) by abel]
    exact V.add_mem hy (hV ⟨0, fun u v huv => by simp [hyy' u v huv.1 huv.2.1]⟩)
  -- the class of the pair
  obtain ⟨F, hFf, hFa, -, hFo⟩ := exists_pair_class (α := α) (β := β) hjab
  obtain ⟨z', hz', hzF⟩ := exists_cocycle_of_hom ha₀
    ((F.comp E.toMonoidHom).comp (FundamentalGroup.map (e : C(tetrahedraSpace c, X)) _))
  obtain ⟨G', hG'⟩ := exists_affine_circleMap hz'
  have hψ' : ψ G' = F := MonoidHom.ext fun g => by
    obtain ⟨q, hq⟩ := (FundamentalGroup.map_homeomorph_bijective e (labelVertex ha₀)).2 (E.symm g)
    have h1 := hzF G' hG' q
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom] at h1
    rw [show E (FundamentalGroup.map (e : C(tetrahedraSpace c, X)) _ q) = g by
      rw [hq, E.apply_symm_apply]] at h1
    rw [← h1]
    show circleHom _ x₀ (E.symm g) = _
    rw [← hq]
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    exact circleHom_eq_of_values _ _ (γ.map e.continuous) γ fun s => by simp
  -- the class of the pair vanishes on the other tori: a potential there
  obtain ⟨f, hf⟩ := exists_potential (c := c) (L := Lo) (hsub _) hz' fun a l hl => by
    obtain ⟨j, g, hg, hj, hgG⟩ := hB _ a l hl
    have hne' : j ≠ ja ∧ j ≠ jb := by
      have hs := hj (sameMember_left hl)
      obtain ⟨-, hnot⟩ := hmem _ ⟨(labelVertex (sameMember_left hl)).1,
        tetrahedraSpace_subset (c := c) (hsub _) (labelVertex (sameMember_left hl)).2⟩
        (labelVertex (sameMember_left hl)).2
      exact ⟨fun h => hnot (.inl (h ▸ hs)), fun h => hnot (.inr (h ▸ hs))⟩
    obtain ⟨p, q, rfl⟩ := mem_peripheralSubgroup.1 hg
    refine Multiplicative.ofAdd.injective ?_
    rw [hgG z' G' hz' hG', hψ', map_mul, map_zpow, map_zpow, hFf, hFo j hne'.1 hne'.2]
    simp
  let z₀ : ℕ → ℕ → ℤ := fun u v => z' u v - (f v - f u)
  have hz₀ : IsListCocycle c z₀ := fun m hm x hx y hy w hw h1 h2 h3 => by
    simp only [z₀, ← hz' m hm x hx y hy w hw h1 h2 h3]
    ring
  have hz₀o : ∀ u v, SameMember (c.1, Lo) u v → z₀ u v = 0 := fun u v h => by
    simp only [z₀, hf u v h, sub_self]
  obtain ⟨G₀, hG₀⟩ := exists_affine_circleMap hz₀
  have hψeq : ∀ {z G z₂ G₂}, IsListCocycle c z → IsCocycleMap c z G → IsListCocycle c z₂ →
      IsCocycleMap c z₂ G₂ → ∀ g j, g ∈ (peripheralSubgroup j : Subgroup
        (BorderedGroup true 0 n α β)) →
      ∃ a l, isWalk (c.1, part (Sa j)) a a l ∧ ψ G g = Multiplicative.ofAdd (cocycleWalkSum z l) ∧
        ψ G₂ g = Multiplicative.ofAdd (cocycleWalkSum z₂ l) := fun hz hG hz₂ hG₂ g j hg => by
    obtain ⟨a, l, hl, hlG⟩ := hA j g hg
    exact ⟨a, l, hl, hlG _ _ hz hG, hlG _ _ hz₂ hG₂⟩
  have hfib : (fibre : BorderedGroup true 0 n α β) ∈ peripheralSubgroup ja :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hpa : (periph ja : BorderedGroup true 0 n α β) ∈ peripheralSubgroup ja :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hsum₀ : ∀ {a l}, isWalk c a a l → cocycleWalkSum z₀ l = cocycleWalkSum z' l :=
      fun {a l} hl => by
    have h1 := walkSum_linear 1 (-1) z' (fun u v => f v - f u) l
    have h2 := walkSum_eq_sub (c := c) (f := f) (y := fun u v => f v - f u) (fun _ _ _ => rfl) hl
    rw [h2] at h1
    simpa [z₀, sub_eq_add_neg] using h1
  have hwalkc : ∀ P {a b l}, isWalk (c.1, L.filter P) a b l → isWalk c a b l :=
      fun P {a b l} hl => by
    induction hl using walk_induction with
    | base hb =>
      obtain ⟨h1, h2, m, hm, hmb⟩ := (isWalk_singleton.1 hb).2.2
      exact isWalk_singleton.2 ⟨rfl, rfl, h1, h2, m, hL m (List.mem_filter.1 hm).1, hmb⟩
    | step u x r _ hux _ ih =>
      exact isWalk_cons_cons.2 ⟨rfl, ⟨hux.1, hux.2.1, hux.2.2.imp fun m hm =>
        ⟨hL m (List.mem_filter.1 hm.1).1, hm.2⟩⟩, ih⟩
  have hz₀U : (fun u v => (z₀ u v : ℚ)) ∉ U := fun hU => by
    obtain ⟨a, l, hl, hlG⟩ := hA ja _ hpa
    have h1 := hlG z' G' hz' hG'
    rw [hψ', hFa, Multiplicative.ofAdd.injective.eq_iff] at h1
    have h2 := cocycleWalkSum_eq_zero_of_mem hU hl
    rw [hsum₀ (hwalkc _ hl), ← h1] at h2
    exact one_ne_zero h2
  -- the first bounded class
  obtain ⟨z₁, hz₁, hz₁o, hz₁U, hz₁b⟩ := exists_bounded_cocycle_vanishing (c := c) Lo U
    (hUsupp U le_rfl) ⟨z₀, hz₀, hz₀o, hz₀U⟩
  obtain ⟨G₁, hG₁⟩ := exists_affine_circleMap hz₁
  set B := cramerBound ((c.1 + 1) * (c.1 + 1)) 3
  -- a third torus kills the fibre
  have hfibre0 : ∀ {z G}, IsListCocycle c z → IsCocycleMap c z G →
      (∀ u v, SameMember (c.1, Lo) u v → z u v = 0) → 2 < n → ψ G fibre = 1 :=
    fun {z G} hz hG hzo hn3 => by
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ ({ja, jb} : Finset (Fin n)) := by
      by_contra! hall
      have := Finset.card_le_card (fun j _ => hall j : (Finset.univ : Finset (Fin n)) ⊆ {ja, jb})
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := Finset.card_le_two (a := ja) (b := jb)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    obtain ⟨a, l, hl, hlG⟩ := hA j fibre (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
    rw [hlG z G hz hG, ← ofAdd_zero]
    refine congrArg _ ((walkSum_eq_sub (c := (c.1, part (Sa j))) (f := fun _ => (0 : ℤ))
      (fun u v huv => ?_) hl).trans (sub_self _))
    rw [sub_self]
    refine hzo u v ⟨huv.1, huv.2.1, huv.2.2.imp fun m hm => ⟨?_, hm.2⟩⟩
    obtain ⟨hmL, hmS⟩ := List.mem_filter.1 hm.1
    refine List.mem_filter.2 ⟨hmL, decide_eq_true fun w hw => ?_⟩
    have hws := of_decide_eq_true hmS w hw
    refine ⟨hfr j hws, fun hor => ?_⟩
    obtain ⟨y, hy, hye⟩ := hws
    rcases hor with ⟨y', hy', hye'⟩ | ⟨y', hy', hye'⟩ <;>
      obtain rfl : y = y' := Subtype.ext (hye.trans hye'.symm)
    · exact disjoint_left.1 (hd hj.1) hy hy'
    · exact disjoint_left.1 (hd hj.2) hy hy'
  -- the bound on the fibre for two tori
  obtain ⟨π₀, hπ₀, ⟨R, hR, hRlen⟩, -, hgen⟩ := exists_bounded_presentation (c := c) ha₀
  have hbound : ∀ {z G}, IsListCocycle c z → IsCocycleMap c z G → (∀ u v, (z u v).natAbs ≤ B) →
      n = 2 → (ψ G fibre).toAdd.natAbs ≤
        2 * ((2 * (c.1 + 1) + 1) * B) * ((c.1 + 1) * (c.1 + 1) *
          (2 * ((c.1 + 3) * ((2 * (c.1 + 1) + 1) * B)) + 1)) := fun {z G} hz hG hzb hn2 => by
    set ρ : FreeGroup (Fin (pairBound c)) →* BorderedGroup true 0 n α β :=
      (E.toMonoidHom.comp (FundamentalGroup.map (e : C(tetrahedraSpace c, X)) _)).comp π₀
    have hbij := FundamentalGroup.map_homeomorph_bijective e (labelVertex ha₀)
    refine le_trans (natAbs_fibre_le_of_generators (κ := Fin (pairBound c)) hα hco hn2 ?_
      (ψ G) (show Function.Surjective ρ from (E.surjective.comp hbij.2).comp hπ₀) (R := R)
      (fun w hw => ?_)
      (M := (2 * (c.1 + 1) + 1) * B) (ℓ := c.1 + 3) (fun s => ?_) fun w hw => ⟨?_, ?_⟩) ?_
    · obtain ⟨x, a, b, hne'⟩ := hcomm
      set Φ := (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x x₀)).trans E
      exact ⟨Φ a, Φ b, fun hc => hne' (by simpa using hc.map Φ.symm.toMonoidHom)⟩
    · rw [← hR, MonoidHom.mem_ker]
      refine hbij.1 (E.injective ?_)
      refine Eq.trans (show ρ w = 1 from MonoidHom.mem_ker.1 hw) ?_
      rw [map_one, map_one]
    · obtain ⟨l, hl, hllen, hlv⟩ := hgen s
      have h1 : ψ G (ρ (FreeGroup.of s)) = circleHom G _ (π₀ (FreeGroup.of s)) := by
        show circleHom _ x₀ (E.symm (E _)) = _
        rw [E.symm_apply_apply]
        obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (π₀ (FreeGroup.of s))
        rw [← hγ]
        exact circleHom_eq_of_values _ _ (γ.map e.continuous) γ fun s => by simp
      rw [h1, circleHom_eq_cocycleHom hz hG, hlv, cocycleHom_walkVal, toAdd_inv, toAdd_ofAdd,
        Int.natAbs_neg]
      exact (natAbs_walkSum_le hzb l).trans (Nat.mul_le_mul_right _ hllen)
    · have : π₀ w = 1 := MonoidHom.mem_ker.1 (hR ▸ Subgroup.subset_normalClosure hw)
      show E (FundamentalGroup.map (e : C(tetrahedraSpace c, X)) _ (π₀ w)) = 1
      rw [this, map_one, map_one]
    · exact ⟨w.toWord, FreeGroup.mk_toWord, hRlen w hw⟩
    · rw [Fintype.card_fin, pairBound]
  -- the class that kills the fibre
  obtain ⟨z, G, hz, hG, hzb, hzo, hzf, hzU⟩ : ∃ z G, IsListCocycle c z ∧ IsCocycleMap c z G ∧
      (∀ u v, (z u v).natAbs ≤ pairClassBound c.1) ∧
      (∀ u v, SameMember (c.1, Lo) u v → z u v = 0) ∧ ψ G fibre = 1 ∧
      (fun u v => (z u v : ℚ)) ∉ U := by
    by_cases hd1 : ψ G₁ fibre = 1
    · exact ⟨z₁, G₁, hz₁, hG₁, fun u v => (hz₁b u v).trans (Nat.le_add_right _ _), hz₁o, hd1,
        hz₁U⟩
    have hn2 : n = 2 := by
      by_contra h3
      exact hd1 (hfibre0 hz₁ hG₁ hz₁o (by omega))
    set y₁ : ℕ → ℕ → ℚ := fun u v => (z₁ u v : ℚ)
    set U₂ := U ⊔ Submodule.span ℚ {y₁}
    have hz₀U₂ : (fun u v => (z₀ u v : ℚ)) ∉ U₂ := fun hmem₂ => by
      obtain ⟨y, hy, w, hw, he⟩ := Submodule.mem_sup.1 hmem₂
      obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hw
      -- the multiple is read on the fibre
      obtain ⟨a, l, hl, hlG⟩ := hA ja _ hfib
      have h0 : cocycleWalkSum z₀ l = 0 := by
        have := hlG z' G' hz' hG'
        rw [hψ', hFf, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff] at this
        rw [hsum₀ (hwalkc _ hl), ← this]
      have h1 : cocycleWalkSum z₁ l ≠ 0 := fun h => hd1 (by rw [hlG z₁ G₁ hz₁ hG₁, h, ofAdd_zero])
      have hcomb : (q.den : ℤ) * cocycleWalkSum z₀ l + -q.num * cocycleWalkSum z₁ l = 0 := by
        rw [← walkSum_linear]
        refine cocycleWalkSum_eq_zero_of_mem ?_ hl
        convert U.smul_mem (q.den : ℚ) hy using 1
        funext u v
        have hv := congrFun (congrFun he u) v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y₁] at hv ⊢
        push_cast
        rw [← hv, ← Rat.den_mul_eq_num]
        ring
      rw [h0, mul_zero, zero_add, mul_eq_zero, neg_eq_zero, or_iff_left h1,
        Rat.num_eq_zero] at hcomb
      rw [hcomb, zero_smul, add_zero] at he
      exact hz₀U (he ▸ hy)
    obtain ⟨z₂, hz₂, hz₂o, hz₂U, hz₂b⟩ := exists_bounded_cocycle_vanishing (c := c) Lo U₂
      (hUsupp U₂ le_sup_left) ⟨z₀, hz₀, hz₀o, hz₀U₂⟩
    obtain ⟨G₂, hG₂⟩ := exists_affine_circleMap hz₂
    set d₁ := (ψ G₁ fibre).toAdd
    set d₂ := (ψ G₂ fibre).toAdd
    let z : ℕ → ℕ → ℤ := fun u v => d₁ * z₂ u v + -d₂ * z₁ u v
    have hz : IsListCocycle c z := fun m hm x hx y hy w hw h1 h2 h3 => by
      simp only [z, ← hz₁ m hm x hx y hy w hw h1 h2 h3, ← hz₂ m hm x hx y hy w hw h1 h2 h3]
      ring
    obtain ⟨G, hG⟩ := exists_affine_circleMap hz
    refine ⟨z, G, hz, hG, fun u v => ?_, fun u v h => by simp [z, hz₁o u v h, hz₂o u v h], ?_, ?_⟩
    · have hb₁ := hbound hz₁ hG₁ hz₁b hn2
      have hb₂ := hbound hz₂ hG₂ hz₂b hn2
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg]
      refine (Nat.add_le_add (Nat.mul_le_mul hb₁ (hz₂b u v))
        (Nat.mul_le_mul hb₂ (hz₁b u v))).trans ?_
      simp only [pairClassBound, B]
      linarith [Nat.zero_le (cramerBound ((c.1 + 1) * (c.1 + 1)) 3)]
    · obtain ⟨a, l, hl, hlG⟩ := hA ja _ hfib
      have e1 := congrArg Multiplicative.toAdd (hlG z₁ G₁ hz₁ hG₁)
      have e2 := congrArg Multiplicative.toAdd (hlG z₂ G₂ hz₂ hG₂)
      rw [toAdd_ofAdd] at e1 e2
      rw [hlG z G hz hG, walkSum_linear, ← e1, ← e2]
      simp only [d₁, d₂, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
      ring
    · intro hmem₂
      refine hz₂U ?_
      have hd : (d₁ : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun h => hd1 (toAdd_eq_zero.1 h)
      rw [show (fun u v => (z₂ u v : ℚ)) = (d₁ : ℚ)⁻¹ • ((fun u v => (z u v : ℚ)) +
          (d₂ : ℚ) • y₁) from ?_]
      · exact Submodule.smul_mem _ _ (add_mem (Submodule.mem_sup_left hmem₂)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))))
      funext u v
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, z, y₁]
      push_cast
      field_simp
      ring
  refine ⟨z, G, hz, hG, hzb, fun u hu => ?_, fun x => ?_, ?_⟩
  · -- one on the other tori
    have hS : ∀ y ∈ frontier X \ (Sa ja ∪ Sa jb),
        connectedComponentIn (frontier X) y ⊆ frontier X \ (Sa ja ∪ Sa jb) := fun y hy w hw => by
      refine ⟨connectedComponentIn_subset _ _ hw, fun hor => hy.2 ?_⟩
      have hc := connectedComponentIn_eq hw
      rcases hor with h | h
      · left
        show y ∈ Sa ja
        rw [show Sa ja = connectedComponentIn (frontier X) y from (hCj h).symm.trans hc.symm]
        exact mem_connectedComponentIn hy.1
      · right
        show y ∈ Sa jb
        rw [show Sa jb = connectedComponentIn (frontier X) y from (hCj h).symm.trans hc.symm]
        exact mem_connectedComponentIn hy.1
    rw [hCj hja, hCj hjb] at hu
    obtain ⟨m, hm, hs, h0⟩ := mem_tetrahedraSpace.1 (hcov _ hS sdiff_subset u hu)
    obtain ⟨o, ho⟩ : ∃ o : Fin (c.1 + 1), (o : ℕ) ∈ m := by
      by_contra! hno
      simpa [fun i => h0 i (hno i)] using hs.2
    rw [hG m (hL m (List.mem_filter.1 hm).1) o ho u h0, Finset.sum_eq_zero fun v _ => ?_]
    · simp
    by_cases hv : (v : ℕ) ∈ m
    · simp [hzo o v ⟨Nat.lt_succ_iff.1 o.isLt, Nat.lt_succ_iff.1 v.isLt, m, hm, ho, hv⟩]
    · simp [h0 v hv]
  · -- no winding along the fibre
    rw [← hX.isFibreClass.natural x₀ x (PathConnectedSpace.somePath x₀ x)]
    refine (circleHom_mulEquivOfPath _ _ _).trans ?_
    have h1 := congrArg (ψ G) hij
    rw [map_zpow, map_zpow, hzf, one_zpow] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_zpow, toAdd_one, smul_eq_mul, mul_eq_zero, or_iff_right hi₀] at h2
    have h3 : ψ G (E (h x₀)) = 1 := toAdd_eq_zero.1 h2
    simpa [ψ] using h3
  · -- no lift on the two tori
    have hpa' : ψ G (periph ja) ≠ 1 := fun h1 => hzU <| by
      obtain ⟨f', hf'⟩ := exists_potential (c := c) (L := part (Sa ja)) (hsub _) hz fun a l hl => by
        obtain ⟨j, g, hg, hj, hgG⟩ := hB _ a l hl
        have hs := hj (sameMember_left hl)
        have hs' := hmem _ ⟨(labelVertex (sameMember_left hl)).1,
          tetrahedraSpace_subset (c := c) (hsub _) (labelVertex (sameMember_left hl)).2⟩
          (labelVertex (sameMember_left hl)).2
        obtain rfl : j = ja := by
          by_contra hne'
          obtain ⟨y, hy, hye⟩ := hs
          obtain ⟨y', hy', hye'⟩ := hs'
          exact disjoint_left.1 (hd hne') hy (Subtype.ext (hye.trans hye'.symm) ▸ hy')
        obtain ⟨p, q, rfl⟩ := mem_peripheralSubgroup.1 hg
        refine Multiplicative.ofAdd.injective ?_
        rw [hgG z G hz hG, map_mul, map_zpow, map_zpow, hzf, h1]
        simp
      exact ⟨fun v => (f' v : ℚ), fun u v huv => by simp [hf' u v huv]⟩
    have hothers : ∀ j, j ≠ ja → j ≠ jb → ψ G (periph j) = 1 := fun j hja' hjb' => by
      obtain ⟨a, l, hl, hlG⟩ := hA j (periph j) (Subgroup.subset_closure (Set.mem_insert _ _))
      rw [hlG z G hz hG, ← ofAdd_zero]
      refine congrArg _ ((walkSum_eq_sub (c := (c.1, part (Sa j))) (f := fun _ => (0 : ℤ))
        (fun u v huv => ?_) hl).trans (sub_self _))
      rw [sub_self]
      refine hzo u v ⟨huv.1, huv.2.1, huv.2.2.imp fun m hm => ⟨?_, hm.2⟩⟩
      obtain ⟨hmL, hmS⟩ := List.mem_filter.1 hm.1
      refine List.mem_filter.2 ⟨hmL, decide_eq_true fun w hw => ?_⟩
      have hws := of_decide_eq_true hmS w hw
      refine ⟨hfr j hws, fun hor => ?_⟩
      obtain ⟨y, hy, hye⟩ := hws
      rcases hor with ⟨y', hy', hye'⟩ | ⟨y', hy', hye'⟩ <;>
        obtain rfl : y = y' := Subtype.ext (hye.trans hye'.symm)
      · exact disjoint_left.1 (hd hja') hy hy'
      · exact disjoint_left.1 (hd hjb') hy hy'
    have hpb' : ψ G (periph jb) ≠ 1 := fun h1 => hpa' <| by
      have hs := sum_periph_eq_zero (fun i => (two_pos.trans_le (hα i)).ne') hzf
      rw [Finset.sum_eq_single ja (fun j _ hj => ?_)
        (fun hh => absurd (Finset.mem_univ ja) hh)] at hs
      · exact toAdd_eq_zero.1 hs
      · by_cases hjb' : j = jb
        · rw [hjb', h1, toAdd_one]
        · rw [hothers j hj hjb', toAdd_one]
    rintro y hy ⟨θ, hθ, hθe⟩
    obtain ⟨j, hyj, hpj⟩ : ∃ j, y ∈ Sa j ∧ ψ G (periph j) ≠ 1 := by
      rcases hy with rfl | rfl
      exacts [⟨ja, hja, hpa'⟩, ⟨jb, hjb, hpb'⟩]
    obtain ⟨v, hv⟩ := exists_torus_loop (hper j)
      (Subgroup.subset_closure (Set.mem_insert _ _) :
        (periph j : BorderedGroup true 0 n α β) ∈ peripheralSubgroup j) (1, 1)
    refine hpj ((hv (G.comp (e.symm : C(X, tetrahedraSpace c)))).symm.trans ?_)
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
    refine (circleHom_eq_of_values _ (G.comp (e.symm : C(X, tetrahedraSpace c))) γ
      (γ.map (φ j).continuous) fun _ => rfl).trans
        (circleHom_eq_one_of_lift _ _ (fun u => ?_) hθ fun x hx => hθe x hx)
    show _ ∈ connectedComponentIn _ y
    rw [hCj hyj]
    exact ⟨_, mem_range_self (γ u), rfl⟩

open Diagram in
/-- The bound of the class of a pair is twenty-two storeys over the labels. -/
theorem pairClassBound_le {k x n : ℕ} (hx : 10 ≤ x) (hn : n ≤ iteratedExp k x) :
    pairClassBound n ≤ iteratedExp (k + 22) x := by
  have hx0 : 0 < x := by omega
  have h2 : ∀ i j, i < j → 2 * iteratedExp i x ≤ iteratedExp j x := fun i j h =>
    (two_mul_iteratedExp_le i hx0).trans (iteratedExp_le_iteratedExp h le_rfl)
  have hs := fun j => self_le_iteratedExp j x
  have hm : ∀ {i j}, i ≤ j → iteratedExp i x ≤ iteratedExp j x := fun h =>
    iteratedExp_le_iteratedExp h le_rfl
  have h21 := h2 k (k + 1) (by omega)
  have hk := hs k
  have hn3 : 2 * n + 3 ≤ iteratedExp (k + 2) x := by
    have := h2 (k + 1) (k + 2) (by omega)
    omega
  have hN : (n + 1) * (n + 1) ≤ iteratedExp (k + 3) x :=
    iteratedExp_mul_le (k := k + 1) hx0 (by omega) (by omega)
  set N := (n + 1) * (n + 1)
  set B := cramerBound N 3 with hB
  have hcr : B ≤ iteratedExp (k + 8) x := by
    refine iteratedExp_mul_le (k := k + 6) hx0 ((Nat.factorial_le_pow N).trans
      (iteratedExp_pow_le hx0 hN hN)) (iteratedExp_pow_le hx0 ?_ hN)
    have := hs (k + 3)
    omega
  set M := (2 * (n + 1) + 1) * B with hM
  have hM' : M ≤ iteratedExp (k + 10) x :=
    iteratedExp_mul_le hx0 (le_trans (by omega) (hn3.trans (hm (by omega)))) hcr
  have ha : (n + 3) * M ≤ iteratedExp (k + 12) x :=
    iteratedExp_mul_le hx0 (le_trans (by omega) (hn3.trans (hm (by omega)))) hM'
  have hb : 2 * ((n + 3) * M) + 1 ≤ iteratedExp (k + 14) x := by
    have := h2 (k + 12) (k + 13) (by omega)
    have := h2 (k + 13) (k + 14) (by omega)
    have := hs (k + 13)
    omega
  have hc : N * (2 * ((n + 3) * M) + 1) ≤ iteratedExp (k + 16) x :=
    iteratedExp_mul_le hx0 (hN.trans (hm (by omega))) hb
  have h2M : 2 * M ≤ iteratedExp (k + 16) x := by
    have := h2 (k + 10) (k + 11) (by omega)
    have := hm (show k + 11 ≤ k + 16 by omega)
    omega
  have hd : 2 * (2 * M * (N * (2 * ((n + 3) * M) + 1))) ≤ iteratedExp (k + 19) x := by
    have : _ ≤ iteratedExp (k + 18) x := iteratedExp_mul_le hx0 h2M hc
    have := h2 (k + 18) (k + 19) (by omega)
    omega
  have he : _ ≤ iteratedExp (k + 21) x :=
    iteratedExp_mul_le hx0 hd (hcr.trans (hm (show k + 8 ≤ k + 19 by omega)))
  have hpair : pairClassBound n = B + 2 * (2 * M * (N * (2 * ((n + 3) * M) + 1))) * B := rfl
  have := h2 (k + 21) (k + 22) (by omega)
  have := hm (show k + 8 ≤ k + 21 by omega)
  omega

end LowDimensionalTopology.Tower
