/-
Orientations glued along open embeddings.
-/
import Canon.Lemmas.Duality.OrientationPush

/-!
# Orientations glued along open embeddings

Let the open embeddings `f i : N i → M` cover `M`, and let orientations of the `N i` have the same
images at common points.  Then `M` has the orientation of these images, and every `f i` carries
the orientation of `N i` to it.

## Main definitions and results

* `AlgebraicTopology.gluedOrientation`: the orientation of the images.
* `AlgebraicTopology.isOrientation_gluedOrientation`,
  `AlgebraicTopology.mapsOrientation_gluedOrientation`.
* `AlgebraicTopology.mapsOrientation_gluedOrientation_of_forall`: maps out of the glued manifold.
-/

open Module Topology Filter

noncomputable section

namespace AlgebraicTopology

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {n : ℕ} {ι : Type*}
  {N : ι → Type} [∀ i, TopologicalSpace (N i)] {f : ∀ i, C(N i, M)}
  {O : ∀ i, singularChain (N i) n → N i → Prop}

/-- An open embedding that covers the identity in charts keeps the orientations of the charts. -/
theorem IsOrientationCycleAt.singularChainPush_of_eventually
    {N : Type} [TopologicalSpace N] {g : C(N, M)} {π : N → EuclideanSpace ℝ (Fin n)}
    {π' : M → EuclideanSpace ℝ (Fin n)}
    {e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hg : Function.Injective g)
    {x : N} (hx' : g x ∈ e'.source) (he' : Set.EqOn e' π' e'.source)
    (h : ∀ᶠ y in 𝓝 x, π' (g y) = π y) {z : singularChain N n}
    (hz : IsOrientationCycleAt π z x) :
    IsOrientationCycleAt π' (singularChainPush n g z) (g x) := by
  obtain ⟨a, ha, t₀, b, b', ht₀, h₀, hb', hdet, hbb', hh⟩ :=
    hz.exists_homologousRel_singularChainPush_of_eventually hg hx' he'
      (A := AffineMap.id ℝ (EuclideanSpace ℝ (Fin n))) h
      (by simp)
  have hb : b' = b := Basis.eq_of_apply_eq fun i => by rw [hbb' i]; rfl
  exact ⟨e', a, ha, t₀, b', hx', he', ht₀, h₀, hb', hb ▸ hdet, hh⟩

/-- The relation of the images of the orientations `O i` under the maps `f i`. -/
def gluedOrientation (f : ∀ i, C(N i, M)) (O : ∀ i, singularChain (N i) n → N i → Prop) :
    singularChain M n → M → Prop :=
  fun z x => ∃ (i : ι) (a : N i), f i a = x ∧
    ∃ z', O i z' a ∧ HomologousRel {x}ᶜ (singularChainPush n (f i) z') z

/-- The images of the orientations agree at common points. -/
def OrientationsAgree (f : ∀ i, C(N i, M)) (O : ∀ i, singularChain (N i) n → N i → Prop) : Prop :=
  ∀ i j (a : N i) (b : N j) z z', f i a = f j b → O i z a → O j z' b →
    HomologousRel {f i a}ᶜ (singularChainPush n (f i) z) (singularChainPush n (f j) z')

/-- The maps carry the orientations to the glued one. -/
theorem mapsOrientation_gluedOrientation (i : ι) :
    MapsOrientation (f i) (O i) (gluedOrientation f O) :=
  fun z a hz => ⟨i, a, rfl, z, hz, HomologousRel.refl _ _⟩

/-- The glued relation is that of any one of the images at a point of it. -/
theorem gluedOrientation_iff (hc : OrientationsAgree f O) {i : ι} {a : N i}
    (hO : IsOrientation (O i)) (z : singularChain M n) :
    gluedOrientation f O z (f i a) ↔
      ∀ z', O i z' a → HomologousRel {f i a}ᶜ (singularChainPush n (f i) z') z := by
  constructor
  · rintro ⟨j, b, hb, z₁, hz₁, h⟩ z' hz'
    exact (hc i j a b z' z₁ hb.symm hz' hz₁).trans h
  · intro h
    obtain ⟨_, hN, z₀, -, hz₀⟩ := hO.exists_nhds a
    exact ⟨i, a, rfl, z₀, hz₀ a (mem_of_mem_nhds hN), h z₀ (hz₀ a (mem_of_mem_nhds hN))⟩

/-- **Gluing of orientations.**  Orientations of open pieces covering `M` which agree where the
pieces meet give an orientation of `M`. -/
theorem isOrientation_gluedOrientation (hf : ∀ i, IsOpenEmbedding (f i))
    (hcov : ∀ x, ∃ i a, f i a = x) (hO : ∀ i, IsOrientation (O i))
    (hc : OrientationsAgree f O) : IsOrientation (gluedOrientation f O) := fun x => by
  obtain ⟨i, a, rfl⟩ := hcov x
  obtain ⟨e, ha, he⟩ := hO i a
  have : Nonempty (N i) := ⟨a⟩
  let φ := (hf i).toOpenPartialHomeomorph
  let e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) := φ.symm.trans e
  have hφ : ∀ b, φ.symm (f i b) = b := fun b => φ.left_inv (Set.mem_univ b)
  have hmem : ∀ b ∈ e.source, f i b ∈ e'.source := fun b hb => by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨b, Set.mem_univ b, rfl⟩, ?_⟩
    rw [Set.mem_preimage, hφ]
    exact hb
  have key : ∀ b ∈ e.source, ∀ z, O i z b →
      IsOrientationCycleAt (⇑e') (singularChainPush n (f i) z) (f i b) := fun b hb z hz =>
    ((he b hb z).1 hz).singularChainPush_of_eventually (hf i).injective (hmem b hb)
      (fun _ _ => rfl) (Filter.Eventually.of_forall fun y => congrArg e (hφ y))
  refine ⟨e', hmem a ha, fun y hy z => ?_⟩
  obtain ⟨⟨b, -, rfl⟩, hb⟩ : y ∈ φ.target ∧ φ.symm y ∈ e.source := by
    rwa [OpenPartialHomeomorph.trans_source] at hy
  rw [hφ] at hb
  rw [gluedOrientation_iff hc (hO i)]
  obtain ⟨_, hN, z₀, -, hz₀⟩ := (hO i).exists_nhds b
  have hz₀b := hz₀ b (mem_of_mem_nhds hN)
  exact ⟨fun h => (key b hb z₀ hz₀b).of_homologousRel (h z₀ hz₀b),
    fun hz z' hz' => (key b hb z' hz').homologousRel hz⟩

/-- An injective map out of the glued manifold carries the glued orientation to one which its
restrictions to the pieces respect. -/
theorem mapsOrientation_gluedOrientation_of_forall {g : C(M, M')} (hg : Function.Injective g)
    {O' : singularChain M' n → M' → Prop} (hO' : IsOrientation O')
    (h : ∀ i, MapsOrientation (g.comp (f i)) (O i) O') :
    MapsOrientation g (gluedOrientation f O) O' := by
  rintro z _ ⟨i, a, rfl, z', hz', hh⟩
  have h1 : O' (singularChainPush n (g.comp (f i)) z') (g (f i a)) := h i z' a hz'
  have h2 := hh.singularChainPush_compl hg
  rw [Set.image_singleton, ← singularChainPush_comp] at h2
  exact hO'.of_homologousRel h1 h2

/-- Orientations which agree on an overlap have the same images in a space containing both. -/
theorem homologousRel_push_of_agree {E A B X : Type} [TopologicalSpace E] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] {OA : singularChain A n → A → Prop}
    {OB : singularChain B n → B → Prop} (hOA : IsOrientation OA) (hOB : IsOrientation OB)
    {O : singularChain E n → E → Prop} (hO : IsOrientation O) {a : C(E, A)} {b : C(E, B)}
    (haO : MapsOrientation a O OA) (hbO : MapsOrientation b O OB) {f : C(A, X)} {g : C(B, X)}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ p, f (a p) = g (b p)) (p : E)
    {z : singularChain A n} {z' : singularChain B n} (hz : OA z (a p)) (hz' : OB z' (b p)) :
    HomologousRel {f (a p)}ᶜ (singularChainPush n f z) (singularChainPush n g z') := by
  obtain ⟨N, hN, w, -, hw⟩ := hO.exists_nhds p
  have hwp := hw p (mem_of_mem_nhds hN)
  have h1 := (hOA.homologousRel hz (haO w p hwp)).singularChainPush_compl hf
  have h2 := (hOB.homologousRel (hbO w p hwp) hz').singularChainPush_compl hg
  rw [Set.image_singleton] at h1 h2
  rw [← singularChainPush_comp] at h1 h2
  rw [← hfg p] at h2
  have e : f.comp a = g.comp b := ContinuousMap.ext hfg
  rw [e] at h1
  exact h1.trans h2

end AlgebraicTopology
