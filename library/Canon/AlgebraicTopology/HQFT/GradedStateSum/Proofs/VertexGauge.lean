/-
The gauge at an interior vertex of a state sum with degrees on the edges.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.VertexReplaceFlips
import Canon.Lemmas.StateSum.Graded.Positional

/-!
# Gauge invariance at a vertex

In a state sum whose label weights depend on a flat system of degrees of the edges let the link
of the vertex `v` be a sphere, and let the normalised sum not change under the moves on a new
point `w` and a tetrahedron at `v`, for all flat degrees that extend the given ones.  Giving `w`
the degrees of `v` or those changed by the gauge, the chain of moves that puts `w` in the place
of `v` ends at the same weights.  So the gauge at `v` does not change the sum.

## Main results

* `StateSum.positionalSum_gaugeDeg_update`: the gauge at `v` does not change the sum.
-/

open PreAbstractSimplicialComplex
open Canon.Bistellar (vertexLink)
open Canon.Pachner (IsSphereTriangles)

namespace StateSum

variable {V : Type*} {G : Type*} [Group G]

/-- The degrees `h` changed by the gauge `l` of the vertices. -/
def gaugeDeg (l : V → G) (h : V → V → G) (a b : V) : G :=
  l b * h a b * (l a)⁻¹

/-- Degrees are flat on a set of vertices if they multiply along its triples. -/
def IsFlatOn (h : V → V → G) (s : Set V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, h a c = h b c * h a b

/-- A gauge keeps flatness. -/
theorem IsFlatOn.gaugeDeg {h : V → V → G} {s : Set V} (hh : IsFlatOn h s) (l : V → G) :
    IsFlatOn (gaugeDeg l h) s := fun a ha b hb c hc => by
  simp only [StateSum.gaugeDeg, hh a ha b hb c hc]
  group

/-- Degrees pulled back along a map of the vertices are flat. -/
theorem IsFlatOn.comp {U : Type*} {h : V → V → G} {t : Set V} (hh : IsFlatOn h t) {π : U → V}
    {s : Set U} (hπ : Set.MapsTo π s t) : IsFlatOn (fun a b => h (π a) (π b)) s :=
  fun _ ha _ hb _ hc => hh _ (hπ ha) _ (hπ hb) _ (hπ hc)

/-- The gauge at no vertex changes nothing. -/
theorem gaugeDeg_of_eq_one {l : V → G} (h : V → V → G) {a b : V} (ha : l a = 1) (hb : l b = 1) :
    gaugeDeg l h a b = h a b := by
  simp [gaugeDeg, ha, hb]

variable {k : Type*} [Field k] {J I₀ : Type*}

/-- The sum sees only the weights of the edges of the complex. -/
theorem positionalSum_congr_weights [LT V] [DecidableEq V] {gp gn : TetWeights k J I₀}
    {Q : Set V} {de de' : V → V → J → k} {wt : V → V → V → I₀ → k}
    {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {P : Set (Fin 4 → V)}
    (h : ∀ e : K.OrdEdge, de e.1.1 e.1.2 = de' e.1.1 e.1.2) :
    positionalSum gp gn Q de wt K P = positionalSum gp gn Q de' wt K P := by
  simp only [positionalSum, h]

variable [LinearOrder V] {gp gn : TetWeights k J I₀} {Q : Set V} {wt : V → V → V → I₀ → k}
  {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)} {F : Finset (Finset V)} {v w : V}

omit [LinearOrder V] in
/-- Along the moves that replace `v` every face is a face of the complex or lies in `w` and a
tetrahedron at `v`. -/
theorem mem_or_subset_of_reflTransGen [DecidableEq V]
    {X : PreAbstractSimplicialComplex V × Set (Fin 4 → V)}
    (hX : Relation.ReflTransGen (IsVertexStarFlip F v w) (K, P) X) :
    ∀ s ∈ X.1.faces, s ∈ K.faces ∨ ∃ f ∈ F, v ∈ f ∧ s ⊆ insert w f := by
  induction hX with
  | refl => exact fun s hs => Or.inl hs
  | tail _ h ih =>
    obtain ⟨-, -, a, b, -, -, -, -, ⟨f, hf, hvf, hab⟩, rfl⟩ := h
    intro s hs
    rcases ((mem_flip).1 hs).2 with h | ⟨-, h⟩
    · exact ih s h
    · exact Or.inr ⟨f, hf, hvf, hab ▸ h⟩

/-- **The gauge at a vertex with spherical link does not change the sum**, if the normalised sum
is unchanged by the moves that replace the vertex, for all flat degrees extending the given
ones. -/
theorem positionalSum_gaugeDeg_update (e : V → V → G → J → k) {c : k} (hc : c ≠ 0)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (hF : ∀ f, f ∈ F ↔ f ∈ K ∧ f.card = 4) (hw : {w} ∉ K) (hvF : ∃ f ∈ F, v ∈ f)
    (hS : IsSphereTriangles (vertexLink F v)) {h : V → V → G}
    (hflat : ∀ f ∈ F, v ∈ f → IsFlatOn h f)
    (hflip : ∀ H : V → V → G,
      (∀ a b, a ≠ v → a ≠ w → b ≠ v → b ≠ w → H a b = h a b) →
      (∀ f ∈ F, v ∈ f → IsFlatOn H (insert w f : Finset V)) →
      ∀ X Y, Relation.ReflTransGen (IsVertexStarFlip F v w) (K, P) X →
        IsVertexStarFlip F v w X Y →
        c⁻¹ ^ X.1.vertices.ncard *
            positionalSum gp gn Q (fun a b => e a b (H a b)) wt X.1 X.2 =
          c⁻¹ ^ Y.1.vertices.ncard *
            positionalSum gp gn Q (fun a b => e a b (H a b)) wt Y.1 Y.2) (g : G) :
    positionalSum gp gn Q (fun a b => e a b (gaugeDeg (Function.update 1 v g) h a b)) wt K P =
      positionalSum gp gn Q (fun a b => e a b (h a b)) wt K P := by
  have hwK : ∀ f ∈ K.faces, w ∉ f := fun f hf hwf => hw
    (mem_of_subset hf (Finset.singleton_subset_iff.2 hwf) (Finset.singleton_nonempty w))
  have hwv : w ≠ v := by
    rintro rfl
    obtain ⟨f, hf, hvf⟩ := hvF
    exact hwK f ((hF f).1 hf).1 hvf
  -- `w` gets the degrees of `v`
  let π : V → V := Function.update id w v
  let h' : V → V → G := fun a b => h (π a) (π b)
  have hπ : ∀ a, a ≠ w → π a = a := fun a ha => Function.update_of_ne ha _ _
  have hflat' : ∀ f ∈ F, v ∈ f → IsFlatOn h' (insert w f : Finset V) := fun f hf hvf =>
    (hflat f hf hvf).comp fun a ha => by
      rcases eq_or_ne a w with rfl | h
      · simpa [π] using hvf
      · simpa [hπ a h, h] using ha
  have hchain : ∀ l : V → G, (∀ a, a ≠ v → a ≠ w → l a = 1) →
      c⁻¹ ^ K.vertices.ncard *
          positionalSum gp gn Q (fun a b => e a b (gaugeDeg l h' a b)) wt K P =
        c⁻¹ ^ (K.map (Equiv.swap v w)).vertices.ncard *
          positionalSum gp gn Q (fun a b => e a b (gaugeDeg l h' a b)) wt
            (K.map (Equiv.swap v w)) ((fun p => Equiv.swap v w ∘ p) '' P) := by
    intro l hl
    have hstep := hflip (gaugeDeg l h') (fun a b hav haw hbv hbw => by
        rw [gaugeDeg_of_eq_one _ (hl a hav haw) (hl b hbv hbw)]
        simp only [h', hπ a haw, hπ b hbw])
      fun f hf hvf => (hflat' f hf hvf).gaugeDeg l
    have key : ∀ Y, Relation.ReflTransGen (IsVertexStarFlip F v w) (K, P) Y →
        c⁻¹ ^ K.vertices.ncard *
            positionalSum gp gn Q (fun a b => e a b (gaugeDeg l h' a b)) wt K P =
          c⁻¹ ^ Y.1.vertices.ncard *
            positionalSum gp gn Q (fun a b => e a b (gaugeDeg l h' a b)) wt Y.1 Y.2 := by
      intro Y hY
      induction hY with
      | refl => rfl
      | tail hY' hYZ ih => exact ih.trans (hstep _ _ hY' hYZ)
    exact key _ (reflTransGen_isVertexStarFlip_map_swap hK hP hF hw hvF hS)
  -- the gauges on `{v, w}` and on `{w}` agree on the edges away from `v`
  have h1 := hchain (Function.update 1 w g) fun a _ ha => Function.update_of_ne ha _ _
  have h2 := hchain (fun a => Function.update (1 : V → G) v g (π a)) fun a ha ha' => by
    rw [hπ a ha', Function.update_of_ne ha]
    rfl
  have hswap : ∀ f ∈ (K.map (Equiv.swap v w)).faces, v ∉ f := by
    rintro f hf hvf
    obtain ⟨f₀, hf₀, rfl⟩ := mem_faces_map.1 hf
    obtain ⟨a, ha, hav⟩ := Finset.mem_image.1 hvf
    exact hwK f₀ hf₀ ((Equiv.swap_apply_eq_iff.1 hav).trans (Equiv.swap_apply_left v w) ▸ ha)
  have hfinal : ∀ p : (K.map (Equiv.swap v w)).OrdEdge,
      e p.1.1 p.1.2 (gaugeDeg (fun a => Function.update (1 : V → G) v g (π a)) h' p.1.1 p.1.2) =
        e p.1.1 p.1.2 (gaugeDeg (Function.update 1 w g) h' p.1.1 p.1.2) := fun p => by
    have hl : ∀ a, a ≠ v →
        Function.update (1 : V → G) v g (π a) = Function.update (1 : V → G) w g a := by
      intro a hav
      rcases eq_or_ne a w with rfl | haw
      · simp [π]
      · simp [hπ a haw, hav, haw]
    have hne : ∀ a ∈ ({p.1.1, p.1.2} : Finset V), a ≠ v := fun a ha e => hswap _ p.2.2 (e ▸ ha)
    simp only [gaugeDeg, hl p.1.1 (hne _ (by simp)), hl p.1.2 (hne _ (by simp))]
  have h12 := mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hc))
    ((h2.trans (congrArg _ (positionalSum_congr_weights hfinal))).trans h1.symm)
  have hne : ∀ (p : K.OrdEdge) a, a ∈ ({p.1.1, p.1.2} : Finset V) → a ≠ w :=
    fun p a ha e => hwK _ p.2.2 (e ▸ ha)
  refine ((positionalSum_congr_weights fun p => ?_).trans h12).trans
    (positionalSum_congr_weights fun p => ?_)
  · simp only [gaugeDeg, h', hπ _ (hne p p.1.1 (by simp)),
      hπ _ (hne p p.1.2 (by simp))]
  · simp only [gaugeDeg, h', hπ _ (hne p p.1.1 (by simp)),
      hπ _ (hne p p.1.2 (by simp)),
      Function.update_of_ne (hne p p.1.1 (by simp)),
      Function.update_of_ne (hne p p.1.2 (by simp))]
    simp

end StateSum
