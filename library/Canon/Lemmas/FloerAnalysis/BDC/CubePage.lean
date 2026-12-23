/-
The first page of a complex over a finite ordered set, filtered by a height of the positions.
-/
import Canon.Lemmas.FloerAnalysis.ALG.CubeComplex
import Canon.Lemmas.FloerAnalysis.ALG.HeightPage

/-!
# The first page, vertex by vertex

Let a differential on generators with positions in a finite ordered set not lower positions, and
let `h` be a strictly monotone height.  The generators of one height split into the complexes of
the single positions of that height, so the first page of the filtration by height is the product
of their homologies (`vertexEquiv`), and its differential is the sum of the maps induced by the
components between positions of consecutive heights (`vertexEquiv_edge`).

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Remark 4.2 and the
proof of Theorem 6.3: the cube is flattened to a filtration by the integers.
-/

namespace FloerAnalysis.CubePage

open HeegaardFloer Finsupp CubeComplex

variable {X P : Type*} [PartialOrder P] [Fintype P] {pos : X → P}
  {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y)
  {h : P → ℤ} (hh : StrictMono h)

include hmono hh in
omit [Fintype P] in
/-- A differential that does not lower positions preserves the steps of the height. -/
theorem step_le_comap (q : ℤ) :
    HeightPage.step (h ∘ pos) q ≤ (HeightPage.step (h ∘ pos) q).comap d := by
  intro z hz
  rw [Submodule.mem_comap, Finsupp.mem_supported']
  intro y hy
  exact apply_eq_zero hmono fun x hx => (Finsupp.mem_supported' _ _).1 hz x fun hxq =>
    hy (le_trans hxq (hh.monotone hx))

variable (pos h) in
/-- The part at one position of an element of one height. -/
noncomputable def toVertex (q : ℤ) (v : P) :
    ({x // (h ∘ pos) x = q} →₀ ZMod 2) →ₗ[ZMod 2] ({x // pos x ∈ ({v} : Set P)} →₀ ZMod 2) :=
  restrict pos {v} ∘ₗ lmapDomain (ZMod 2) (ZMod 2) Subtype.val

omit [PartialOrder P] [Fintype P] in
/-- An element of one height vanishes at the generators of the other heights. -/
theorem mapDomain_val_apply {q : ℤ} (u : {x // (h ∘ pos) x = q} →₀ ZMod 2) {x : X}
    (hx : h (pos x) ≠ q) : Finsupp.mapDomain Subtype.val u x = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := Subtype.val) u x
    (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hx hy)

omit [PartialOrder P] [Fintype P] in
/-- The value of a part at one position. -/
theorem toVertex_apply {q : ℤ} {v : P} (hv : h v = q) (u : {x // (h ∘ pos) x = q} →₀ ZMod 2)
    (z : {x // pos x ∈ ({v} : Set P)}) :
    toVertex pos h q v u z = u ⟨z.1, by rw [Function.comp_apply, z.2, hv]⟩ :=
  Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective u
    ⟨z.1, by rw [Function.comp_apply, z.2, hv]⟩

omit [PartialOrder P] [Fintype P] in
/-- An element of one height is determined by its parts at the positions of that height. -/
theorem ext_toVertex {q : ℤ} {u u' : {x // (h ∘ pos) x = q} →₀ ZMod 2}
    (he : ∀ v, h v = q → toVertex pos h q v u = toVertex pos h q v u') : u = u' := by
  refine Finsupp.ext fun x => ?_
  have := DFunLike.congr_fun (he (pos x.1) x.2) ⟨x.1, rfl⟩
  rw [toVertex_apply (show h (pos x.1) = q from x.2),
    toVertex_apply (show h (pos x.1) = q from x.2)] at this
  exact this

include hmono hh in
omit [Fintype P] in
/-- Taking the part at one position commutes with the differentials. -/
theorem toVertex_comm {q : ℤ} {v : P} (hv : h v = q) :
    toVertex pos h q v ∘ₗ HeightPage.block (h ∘ pos) d q q =
      part pos d {v} ∘ₗ toVertex pos h q v := by
  refine LinearMap.ext fun u => Finsupp.ext fun z => ?_
  have hz : pos z.1 = v := z.2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, toVertex_apply hv]
  refine apply_congr hmono fun x hx => ?_
  rcases hx.lt_or_eq with hlt | heq
  · have hne : pos x ∉ ({v} : Set P) := fun hxv => hlt.ne (hxv.trans hz.symm)
    rw [extend_apply_of_notMem _ hne]
    exact mapDomain_val_apply u fun hq => (hh hlt).ne (by rw [hq, hz, hv])
  · exact (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
      (toVertex pos h q v u) ⟨x, heq.trans hz⟩).symm

variable (pos d h) in
/-- The map to the homologies of the positions of one height. -/
noncomputable def vertexMap (q : ℤ) :
    differentialHomology (HeightPage.block (h ∘ pos) d q q) →ₗ[ZMod 2]
      ∀ v : {v : P // h v = q}, differentialHomology (part pos d {v.1}) :=
  LinearMap.pi fun v => homologyMap (toVertex pos h q v.1) (toVertex_comm hmono hh v.2)

omit [Fintype P] in
/-- On a class the map takes the parts at the positions. -/
theorem vertexMap_homologyMk (q : ℤ)
    (u : LinearMap.ker (HeightPage.block (h ∘ pos) d q q)) (v : {v : P // h v = q}) :
    vertexMap pos d hmono h hh q (homologyMk _ u) v =
      homologyMk (part pos d {v.1}) ⟨toVertex pos h q v.1 u.1, by
        rw [LinearMap.mem_ker]
        have := LinearMap.congr_fun (toVertex_comm hmono hh v.2) u.1
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 u.2, map_zero] at this
        exact this.symm⟩ :=
  rfl

open Classical in
/-- The map to the homologies of the positions is bijective. -/
theorem vertexMap_bijective (q : ℤ) : Function.Bijective (vertexMap pos d hmono h hh q) := by
  have combine : ∀ a : ∀ v : {v : P // h v = q}, {x // pos x ∈ ({v.1} : Set P)} →₀ ZMod 2,
      ∃ u : {x // (h ∘ pos) x = q} →₀ ZMod 2, ∀ v : {v : P // h v = q},
        toVertex pos h q v.1 u = a v := fun a => by
    refine ⟨HeightPage.restrict (h ∘ pos) q (∑ v, extend pos {v.1} (a v)), fun v => ?_⟩
    refine Finsupp.ext fun z => ?_
    rw [toVertex_apply v.2]
    change (∑ w, extend pos {w.1} (a w) : X →₀ ZMod 2) z.1 = a v z
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single v]
    · exact Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective (a v) z
    · intro w _ hw
      exact extend_apply_of_notMem _ fun hzw => hw (Subtype.ext (hzw.symm.trans z.2))
    · exact fun hv => absurd (Finset.mem_univ v) hv
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨u, rfl⟩ := homologyMk_surjective _ x
    have hb : ∀ v : {v : P // h v = q}, ∃ a, part pos d {v.1} a = toVertex pos h q v.1 u.1 :=
      fun v => homologyMk_eq_zero_iff.1 (congrFun hx v)
    choose a ha using hb
    obtain ⟨w, hw⟩ := combine a
    refine homologyMk_eq_zero_iff.2 ⟨w, ext_toVertex fun v hv => ?_⟩
    have := LinearMap.congr_fun (toVertex_comm hmono hh hv) w
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at this
    rw [this, hw ⟨v, hv⟩]
    exact ha ⟨v, hv⟩
  · choose c hc using fun v => homologyMk_surjective _ (y v)
    obtain ⟨u, hu⟩ := combine fun v => (c v).1
    refine ⟨homologyMk _ ⟨u, ?_⟩, funext fun v => ?_⟩
    · refine LinearMap.mem_ker.2 (ext_toVertex fun v hv => ?_)
      have := LinearMap.congr_fun (toVertex_comm hmono hh hv) u
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at this
      rw [this, hu ⟨v, hv⟩, map_zero]
      exact LinearMap.mem_ker.1 (c ⟨v, hv⟩).2
    · rw [vertexMap_homologyMk, ← hc v]
      exact congrArg (homologyMk _) (Subtype.ext (hu v))

variable (pos d h) in
/-- **The generators of one height have the homology of their positions.** -/
noncomputable def vertexEquiv (q : ℤ) :
    differentialHomology (HeightPage.block (h ∘ pos) d q q) ≃ₗ[ZMod 2]
      ∀ v : {v : P // h v = q}, differentialHomology (part pos d {v.1}) :=
  LinearEquiv.ofBijective _ (vertexMap_bijective hmono hh q)

include hh in
omit [Fintype P] in
/-- Two positions of consecutive heights form a convex set. -/
theorem ordConnected_pair {v w : P} (hvw : h w = h v + 1) :
    ({v} ∪ {w} : Set P).OrdConnected := by
  refine ⟨fun a ha b hb c hc => ?_⟩
  rcases hc.1.eq_or_lt with rfl | h1
  · exact ha
  rcases hc.2.eq_or_lt with rfl | h2
  · exact hb
  have := hh h1
  have := hh h2
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

omit [PartialOrder P] [Fintype P] in
/-- Positions of consecutive heights differ. -/
theorem disjoint_pair {v w : P} (hvw : h w = h v + 1) : Disjoint ({v} : Set P) {w} :=
  Set.disjoint_singleton.2 fun e => by rw [e] at hvw; omega

/-- The map induced between the homologies of two positions of consecutive heights. -/
noncomputable def edgeMap {v w : P} (hvw : h w = h v + 1) (hd : d ∘ₗ d = 0) :
    differentialHomology (part pos d {v}) →ₗ[ZMod 2] differentialHomology (part pos d {w}) :=
  homologyMap (component pos d {v} {w})
    (connecting_comm hmono hd (disjoint_pair hvw) (ordConnected_pair hh hvw))

/-- **The differential of the first page, edge by edge.** -/
theorem vertexEquiv_edge (hd : d ∘ₗ d = 0) (q : ℤ)
    (x : differentialHomology (HeightPage.block (h ∘ pos) d q q))
    (w : {w : P // h w = q + 1}) :
    vertexEquiv pos d hmono h hh (q + 1)
        (homologyMap (HeightPage.block (h ∘ pos) d q (q + 1))
          (HeightPage.block_succ_comm hd (step_le_comap hmono hh) q) x) w =
      ∑ v : {v : P // h v = q},
        edgeMap hmono hh (v := v.1) (w := w.1) (by rw [w.2, v.2]) hd
          (vertexEquiv pos d hmono h hh q x v) := by
  classical
  obtain ⟨u, rfl⟩ := homologyMk_surjective _ x
  change vertexMap pos d hmono h hh (q + 1) (homologyMap _ _ (homologyMk _ u)) w =
    ∑ v : {v : P // h v = q}, homologyMap _ _ (vertexMap pos d hmono h hh q (homologyMk _ u) v)
  rw [homologyMap_homologyMk, vertexMap_homologyMk]
  simp only [vertexMap_homologyMk, homologyMap_homologyMk]
  rw [← map_sum]
  refine congrArg (homologyMk _) (Subtype.ext ?_)
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finsupp.ext fun z => ?_
  rw [Finsupp.finsetSum_apply, toVertex_apply w.2]
  change d (Finsupp.mapDomain Subtype.val u.1) z.1 =
    ∑ v : {v : P // h v = q}, d (extend pos {v.1} (toVertex pos h q v.1 u.1)) z.1
  rw [← Finsupp.finsetSum_apply, ← map_sum]
  refine congrArg (fun t => d t z.1) (Finsupp.ext fun x => ?_)
  rw [Finsupp.finsetSum_apply]
  by_cases hx : h (pos x) = q
  · rw [Finset.sum_eq_single ⟨pos x, hx⟩]
    · exact (Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
        (toVertex pos h q (pos x) u.1) ⟨x, rfl⟩).symm
    · exact fun v _ hv => extend_apply_of_notMem _ fun e => hv (Subtype.ext e.symm)
    · exact fun hv => absurd (Finset.mem_univ _) hv
  · rw [mapDomain_val_apply u.1 hx, Finset.sum_eq_zero fun v _ =>
      extend_apply_of_notMem _ fun e => hx (by rw [e, v.2])]

end FloerAnalysis.CubePage
