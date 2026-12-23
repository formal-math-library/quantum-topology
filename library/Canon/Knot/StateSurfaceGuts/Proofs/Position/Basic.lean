/-
Families of bands and their straight positions against a disc system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Interface
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.TopManifold.Boundary

/-!
# Straight positions of bands

A family of bands is a finite set of disjoint essential annuli and product discs of a pair.  It is
straight against a disc system when, near the middle discs, it is the product of the place where
it meets them, which is a finite set of disjoint arcs and circles, the arcs having their ends on
the rims away from the ends of the edges.  Normal positions are straight positions without circles
and with the fewest meetings on the rims.

## Main definitions

* `SkeinStructure.Guts.IsBandFamily`: families of bands.
* `SkeinStructure.Guts.DiscSystem.IsStraight`, `SkeinStructure.Guts.DiscSystem.IsRimStraight`:
  straight position, and straight position on the boundary alone.
* `SkeinStructure.Guts.DiscSystem.rimCrossings`, `SkeinStructure.Guts.DiscSystem.arcPart`: the
  meetings on the rims, and the part of the meetings that reaches them.

## Main results

* `SkeinStructure.Guts.IsBandFamily.map`: an isotopy that keeps the pair carries families to
  families.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {P : Set X} {P' : Set X'}

/-- A family of bands: disjoint essential annuli `a i` and product discs `q j`, parametrised with
exactly their two horizontal sides in `P`, of which only the four corners lie on the parabolic
part. -/
structure IsBandFamily (P : Set X) {k l : ℕ} (a : Fin k → C(Circle × I, X))
    (q : Fin l → C(I × I, X)) : Prop where
  annulus : ∀ i, IsEmbedding (a i) ∧ Manifold3.IsEssentialAnnulus P (range (a i)) ∧
    ∀ p, a i p ∈ P ↔ p.2 = 0 ∨ p.2 = 1
  square : ∀ j, IsEmbedding (q j) ∧ Manifold3.IsEssentialProductDisc P (range (q j)) ∧
    ∀ p, q j p ∈ P ↔ p.2 = 0 ∨ p.2 = 1
  corner : ∀ j p, q j p ∈ P → q j p ∈ parabolic P → p.1 = 0 ∨ p.1 = 1
  disjoint : Pairwise fun i j =>
    Disjoint (Sum.elim (fun i => range (a i)) (fun j => range (q j)) i)
      (Sum.elim (fun i => range (a i)) (fun j => range (q j)) j)

/-- The union of the bands of a family. -/
def bandUnion {k l : ℕ} (a : Fin k → C(Circle × I, X)) (q : Fin l → C(I × I, X)) : Set X :=
  (⋃ i, range (a i)) ∪ ⋃ j, range (q j)

/-- A homeomorphism of pairs carries the parabolic part onto the parabolic part. -/
theorem image_parabolic_homeomorph (e : X ≃ₜ X') (hP : e '' P = P') :
    e '' parabolic P = parabolic P' := by
  rw [parabolic, parabolic, e.image_closure, image_sdiff e.injective,
    TopManifold.image_boundary e, hP]

/-- A homeomorphism of pairs carries annuli that are not parallel into `P` to such annuli,
and so essential annuli to essential annuli. -/
theorem isEssentialAnnulus_image {A : Set X} (e : X ≃ₜ X') (hP : e '' P = P')
    (hA : Manifold3.IsEssentialAnnulus P A) : Manifold3.IsEssentialAnnulus P' (e '' A) := by
  obtain ⟨c, hc, rfl, hends, hinj, hpar⟩ := hA
  have hsymm : e.symm '' P' = P := by
    conv_lhs => rw [← hP]
    rw [← image_comp, e.symm_comp_self, image_id]
  have hpl : ∀ x, x ∈ P \ parabolic P → e x ∈ P' \ parabolic P' := fun x hx => by
    refine ⟨hP ▸ mem_image_of_mem e hx.1, fun h => hx.2 ?_⟩
    rw [← image_parabolic_homeomorph e hP] at h
    exact e.injective.mem_set_image.1 h
  refine ⟨e ∘ c, e.isOpenEmbedding.comp hc, by rw [← range_comp]; rfl,
    fun z => ⟨hpl _ (hends z).1, hpl _ (hends z).2⟩, hinj.image e, ?_⟩
  rintro ⟨g, hg, h0, hs, h1⟩
  refine hpar ⟨e.symm ∘ g, e.symm.isEmbedding.comp hg, fun p => ?_, fun p s h => ?_, fun p => ?_⟩
  · show e.symm (g (p, 0)) = c (p, 0)
    rw [h0]
    exact e.symm_apply_apply _
  · exact hsymm ▸ mem_image_of_mem _ (hs p s h)
  · exact hsymm ▸ mem_image_of_mem _ (h1 p)

/-- A homeomorphism keeping `P` carries essential product discs to essential product discs. -/
theorem isEssentialProductDisc_image {Q : Set X} (e : X ≃ₜ X) (hP : e '' P = P)
    (hQ : Manifold3.IsEssentialProductDisc P Q) :
    Manifold3.IsEssentialProductDisc P (e '' Q) := by
  obtain ⟨c, hc, rfl, hends, hpar⟩ := hQ
  have hmem : ∀ x, e x ∈ P ↔ x ∈ P := fun x => by
    conv_lhs => rw [← hP]
    exact e.injective.mem_set_image
  refine ⟨e ∘ c, e.isOpenEmbedding.comp hc, by rw [← range_comp]; rfl,
    fun p => (hmem _).trans (hends p), ?_⟩
  rintro ⟨g, hg, h0, hs, hv, h1⟩
  refine hpar ⟨e.symm ∘ g, e.symm.isEmbedding.comp hg, fun p => ?_, fun p s h => ?_,
    fun p s h => ?_, fun p => ?_⟩
  · show e.symm (g (p, 0)) = c (p, 0)
    rw [h0]
    exact e.symm_apply_apply _
  · exact (hmem _).1 (by rw [Function.comp_apply, e.apply_symm_apply]; exact hs p s h)
  · have h := hv p s h
    change g (p, s) ∈ parabolic P at h
    rw [← image_parabolic_homeomorph e hP] at h
    obtain ⟨x, hx, hxe⟩ := h
    show e.symm (g (p, s)) ∈ parabolic P
    rwa [← hxe, e.symm_apply_apply]
  · have h := h1 p
    rw [← TopManifold.image_boundary e] at h
    obtain ⟨x, hx, hxe⟩ := h
    show e.symm (g (p, 1)) ∈ TopManifold.boundary 3 X
    rwa [← hxe, e.symm_apply_apply]

/-- An isotopy that keeps `P` carries a family of bands to a family of bands. -/
theorem IsBandFamily.map {k l : ℕ} {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)}
    (H : IsBandFamily P a q) {h : I → X ≃ₜ X} (hh : KeepsSet P h) (t : I) :
    IsBandFamily P (fun i => (h t : C(X, X)).comp (a i)) fun j => (h t : C(X, X)).comp (q j) := by
  have hP := hh.2.2 t
  have hmem : ∀ x, h t x ∈ P ↔ x ∈ P := fun x => by
    conv_lhs => rw [← hP]
    exact (h t).injective.mem_set_image
  refine ⟨fun i => ⟨(h t).isEmbedding.comp (H.annulus i).1, ?_, fun p => ?_⟩,
    fun j => ⟨(h t).isEmbedding.comp (H.square j).1, ?_, fun p => ?_⟩,
    fun j p hp hq => H.corner j p ((hmem _).1 hp) ?_, fun i j hij => ?_⟩
  · simpa [range_comp] using isEssentialAnnulus_image (h t) hP (H.annulus i).2.1
  · exact (hmem _).trans ((H.annulus i).2.2 p)
  · simpa [range_comp] using isEssentialProductDisc_image (h t) hP (H.square j).2.1
  · exact (hmem _).trans ((H.square j).2.2 p)
  · rw [← image_parabolic_homeomorph (h t) hP] at hq
    exact (h t).injective.mem_set_image.1 hq
  · have key := (H.disjoint hij).image (u := univ) (h t).injective.injOn (subset_univ _)
      (subset_univ _)
    cases i <;> cases j <;> simpa [range_comp] using key

/-- An isotopy carries the union of a family to the union of the carried family. -/
theorem image_bandUnion {k l : ℕ} (a : Fin k → C(Circle × I, X)) (q : Fin l → C(I × I, X))
    (e : X ≃ₜ X) :
    e '' bandUnion a q =
      bandUnion (fun i => (e : C(X, X)).comp (a i)) fun j => (e : C(X, X)).comp (q j) := by
  simp [bandUnion, image_union, image_iUnion, range_comp]

namespace DiscSystem

variable {m : ℕ} (D : DiscSystem P m)

/-- The meetings of a set with the middle discs on the boundary. -/
def rimCrossings (T : Set X) : Set X :=
  T ∩ D.middle ∩ TopManifold.boundary 3 X

/-- The meetings of a set with the middle discs in a component that reaches the boundary. -/
def arcPart (T : Set X) : Set X :=
  {x ∈ T ∩ D.middle |
    (connectedComponentIn (T ∩ D.middle) x ∩ TopManifold.boundary 3 X).Nonempty}

/-- A set is straight at the rims when it meets them in finitely many points, none the end of an
edge, and near them on the boundary is their product. -/
structure IsRimStraight (T : Set X) : Prop where
  finite : (D.rimCrossings T).Finite
  notMem_corner : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
    ((z : ℂ) ^ D.sides i).im = 0 → D.slab i (z, 0) ∉ T
  exists_width : ∃ ε > (0 : ℝ), ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ),
    ‖(z : ℂ)‖ = 1 → |t| ≤ ε → (D.slab i (z, t) ∈ T ↔ D.slab i (z, 0) ∈ T)

/-- A set is straight against the discs when near them it is the product of its meetings with
them, and these are finitely many disjoint arcs and circles, the arcs with exactly their ends on
the rims, none at the end of an edge. -/
structure IsStraight (T : Set X) : Prop where
  notMem_corner : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
    ((z : ℂ) ^ D.sides i).im = 0 → D.slab i (z, 0) ∉ T
  exists_width : ∃ ε > (0 : ℝ), ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ),
    |t| ≤ ε → (D.slab i (z, t) ∈ T ↔ D.slab i (z, 0) ∈ T)
  arcs : ∀ i : Fin m, ∃ (a b : ℕ) (α : Fin a → C(I, closedBall (0 : ℂ) 1))
    (γ : Fin b → C(Circle, closedBall (0 : ℂ) 1)),
    (∀ j, IsEmbedding (α j)) ∧ (∀ j, IsEmbedding (γ j)) ∧
    Pairwise (fun j j' => Disjoint (range (α j)) (range (α j'))) ∧
    Pairwise (fun j j' => Disjoint (range (γ j)) (range (γ j'))) ∧
    (∀ j j', Disjoint (range (α j)) (range (γ j'))) ∧
    (∀ j s, ‖((α j s : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1) ∧
    (∀ j u, ‖((γ j u : closedBall (0 : ℂ) 1) : ℂ)‖ < 1) ∧
    {z | D.slab i (z, 0) ∈ T} = (⋃ j, range (α j)) ∪ ⋃ j, range (γ j)

variable {D}

end DiscSystem

end SkeinStructure.Guts

end
