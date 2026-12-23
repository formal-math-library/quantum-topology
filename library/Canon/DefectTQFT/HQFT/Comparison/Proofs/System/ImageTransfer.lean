/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Image
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.TransferFrozen

/-!
# The functional of a family of systems carried into one space

When the systems of a family meet one another only at points that are middles of the first part,
the functional of their union on the first part is the product over the family of the sums over
the middles of each system away from the first part.

## Main results

* `FieldTheoryResults.RimSystem.assignSum_image_of_eq_imp`: sums carried along a map injective at the set.
* `FieldTheoryResults.RimSystem.transferFunctional_imageSystem`: the product of the functionals.
-/

open Function Set StateSum
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

/-- **A sum carried along a map** under which no point of the set meets another point. -/
theorem assignSum_image_of_eq_imp {W W' J R : Type*} [CommSemiring R] {col : W → Finset J}
    {col' : W' → Finset J} {E : Finset W'} {i : W' → W}
    (hi : ∀ x, ∀ y ∈ E, i x = i y → x = y) (hcol : ∀ x ∈ E, col (i x) = col' x) (b : W → J)
    {F : (W → J) → R} {F' : (W' → J) → R} (hF : ∀ χ, F χ = F' (χ ∘ i)) :
    assignSum col (E.image i) b F = assignSum col' E (b ∘ i) F' := by
  refine Finset.sum_bij (fun f _ x hx => f (i x) (Finset.mem_image_of_mem i hx))
    (fun f hf => Finset.mem_pi.2 fun x hx => hcol x hx ▸ Finset.mem_pi.1 hf _ _)
    (fun f _ g _ e => ?_) (fun g hg => ?_) fun f _ => ?_
  · funext y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact congrFun (congrFun e x) hx
  · have hpre : ∀ y ∈ E.image i, ∃ x, ∃ h : x ∈ E, i x = y := fun y hy =>
      let ⟨x, hx, e⟩ := Finset.mem_image.1 hy
      ⟨x, hx, e⟩
    choose p hp hp' using hpre
    refine ⟨fun y hy => g (p y hy) (hp y hy), Finset.mem_pi.2 fun y hy => ?_, ?_⟩
    · have e := Finset.mem_pi.1 hg _ (hp y hy)
      rwa [← hcol _ (hp y hy), hp' y hy] at e
    · funext x hx
      have e : p (i x) (Finset.mem_image_of_mem i hx) = x := hi _ x hx (hp' _ _)
      have key : ∀ z (hz : z ∈ E), z = x → g z hz = g x hx := by
        rintro z hz rfl
        rfl
      exact key _ _ e
  · refine (hF _).trans (congrArg F' (funext fun x => ?_))
    rw [comp_apply]
    by_cases hx : x ∈ E
    · rw [dif_pos (Finset.mem_image_of_mem i hx), dif_pos hx]
    · have h' : i x ∉ E.image i := fun h => by
        obtain ⟨z, hz, e⟩ := Finset.mem_image.1 h
        exact hx (hi x z hz e.symm ▸ hz)
      rw [dif_neg h', dif_neg hx]
      rfl

/-- **The sum over images of sets that are apart**, of a product of functions of the values
pulled back, is the product of the sums over the sets. -/
theorem assignSum_biUnion_image_prod {W ι J R : Type*} [hW : DecidableEq W] [Fintype ι]
    [CommSemiring R] {V : ι → Type*} {i : ∀ c, V c → W} {S A : ∀ c, Finset (V c)}
    (hsep : ∀ c, ∀ v ∈ S c, ∀ c' v', i c v = i c' v' → (⟨c, v⟩ : Σ c, V c) = ⟨c', v'⟩)
    {col : W → Finset J} {col' : ∀ c, V c → Finset J}
    (hcol : ∀ c, ∀ v ∈ S c, col (i c v) = col' c v) {b : W → J} {b' : ∀ c, V c → J}
    (hb : ∀ c, ∀ v ∈ A c, v ∉ S c → b (i c v) = b' c v) {g : ∀ c, (V c → J) → R}
    (hg : ∀ c ⦃χ χ'⦄, EqOn χ χ' ↑(A c) → g c χ = g c χ') :
    (assignSum col (Finset.univ.biUnion fun c => (S c).image (i c)) b
        fun χ => ∏ c, g c (χ ∘ i c)) =
      ∏ c, assignSum (col' c) (S c) (b' c) (g c) := by
  obtain rfl : hW = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hoff : ∀ {c c' : ι} (v : V c), c' ≠ c → i c v ∉ (S c').image (i c') := fun v hne h => by
    obtain ⟨v', hv', e⟩ := Finset.mem_image.1 h
    exact hne (Sigma.mk.inj (hsep _ v' hv' _ v e)).1
  refine (assignSum_biUnion_prod (g := fun c χ => g c (χ ∘ i c)) _ _
    (fun c _ c' _ hne => Finset.disjoint_left.2 fun x hx hx' => ?_)
    fun c _ χ χ' h => congrArg (g c) (funext fun v => h _ fun c' _ hne => hoff v hne)).trans ?_
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    exact hoff v hne.symm hx'
  refine Finset.prod_congr rfl fun c _ => Eq.trans (assignSum_image_of_eq_imp
    (fun x y hy e => (eq_of_heq (Sigma.mk.inj (hsep c y hy c x e.symm)).2).symm) (hcol c) b
    fun χ => rfl) ?_
  exact assignSum_congr_of_eqOn (hg c) (hb c)

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

section Self

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} {k : Type*} [Field k]
  {J I₀ : Type*} (gp gn : TetWeights k J I₀) (st : J → J → J → Finset I₀)

/-- A system is a part of itself. -/
theorem isPart_self : IsPart T T (ContinuousMap.id W) id :=
  ⟨injective_id, fun _ _ => rfl, fun _ => rfl⟩

/-- The states of a face see the labels at the middles of the edges of the system. -/
theorem stateSet_congr_edgeCentres {χ χ' : W → J} (h : EqOn χ χ' ↑T.edgeCentres) {x : W}
    (hx : x ∈ T.faceCentres) : stateSet T st χ x = stateSet T st χ' x :=
  isPart_self.stateSet_congr st (by simpa using h) (by simpa using hx)

/-- The weights of a system see the values at its middles. -/
theorem prod_cellWeight_congr_centres {χ χ' : W → J} {s s' : W → I₀}
    (hχ : EqOn χ χ' ↑T.edgeCentres) (hs : EqOn s s' ↑T.faceCentres) :
    ∏ t, cellWeight T gp gn t χ s = ∏ t, cellWeight T gp gn t χ' s' :=
  isPart_self.prod_cellWeight_congr gp gn (by simpa using hχ) (by simpa using hs)

end Self

section Centres

variable {W : Type} [TopologicalSpace W] {ι : Type} [Fintype ι] {V : ι → Type}
  [∀ c, TopologicalSpace (V c)] {Bc : ∀ c, Set (V c)}
  (T : ∀ c, TetraSystem (V c) (Bc c)) (j : ∀ c, C(V c, W)) (hj : IsAlone T j)

/-- The middles of the edges of a numbered tetrahedron in the union. -/
theorem edgeCentre_imageSystem (c : ι) (t : Fin (T c).card) (a b : Fin 4) :
    (imageSystem T j hj).edgeCentre (imageIndex T ⟨c, t⟩) a b =
      toImage j c ((T c).edgeCentre t a b) :=
  congrArg (fun f : C(stdSimplex ℝ (Fin 4), imageSet j) => f (edgeMiddle a b))
    (imageCell_index T j c t)

/-- The middles of the faces of a numbered tetrahedron in the union. -/
theorem faceCentre_imageSystem (c : ι) (t : Fin (T c).card) (i : Fin 4) :
    (imageSystem T j hj).faceCentre (imageIndex T ⟨c, t⟩) i =
      toImage j c ((T c).faceCentre t i) :=
  congrArg (fun f : C(stdSimplex ℝ (Fin 4), imageSet j) => f (faceMiddle i))
    (imageCell_index T j c t)

/-- The middles of the edges of the union. -/
theorem edgeCentres_imageSystem :
    (imageSystem T j hj).edgeCentres =
      Finset.univ.biUnion fun c => (T c).edgeCentres.image (toImage j c) := by
  ext x
  simp only [TetraSystem.mem_edgeCentres, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨u, a, b, hab, rfl⟩
    obtain ⟨⟨c, t⟩, rfl⟩ := (imageIndex T).surjective u
    exact ⟨c, _, ⟨t, a, b, hab, rfl⟩, (edgeCentre_imageSystem T j hj c t a b).symm⟩
  · rintro ⟨c, v, ⟨t, a, b, hab, rfl⟩, rfl⟩
    exact ⟨_, a, b, hab, edgeCentre_imageSystem T j hj c t a b⟩

/-- The middles of the faces of the union. -/
theorem faceCentres_imageSystem :
    (imageSystem T j hj).faceCentres =
      Finset.univ.biUnion fun c => (T c).faceCentres.image (toImage j c) := by
  ext x
  simp only [TetraSystem.mem_faceCentres, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨u, i, rfl⟩
    obtain ⟨⟨c, t⟩, rfl⟩ := (imageIndex T).surjective u
    exact ⟨c, _, ⟨t, i, rfl⟩, (faceCentre_imageSystem T j hj c t i).symm⟩
  · rintro ⟨c, v, ⟨t, i, rfl⟩, rfl⟩
    exact ⟨_, i, faceCentre_imageSystem T j hj c t i⟩

/-- The vertices of the union. -/
theorem vertexPoints_imageSystem :
    (imageSystem T j hj).vertexPoints =
      Finset.univ.biUnion fun c => (T c).vertexPoints.image (toImage j c) := by
  ext x
  simp only [TetraSystem.mem_vertexPoints, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and]
  have key : ∀ (c : ι) (t : Fin (T c).card) (i : Fin 4),
      (imageSystem T j hj).cell (imageIndex T ⟨c, t⟩) (stdSimplex.vertex i) =
        toImage j c ((T c).cell t (stdSimplex.vertex i)) := fun c t i =>
    congrArg (fun f : C(stdSimplex ℝ (Fin 4), imageSet j) => f (stdSimplex.vertex i))
      (imageCell_index T j c t)
  constructor
  · rintro ⟨u, i, rfl⟩
    obtain ⟨⟨c, t⟩, rfl⟩ := (imageIndex T).surjective u
    exact ⟨c, _, ⟨t, i, rfl⟩, (key c t i).symm⟩
  · rintro ⟨c, v, ⟨t, i, rfl⟩, rfl⟩
    exact ⟨_, i, key c t i⟩

variable {k : Type*} [Field k] {J I₀ : Type*} (gp gn : TetWeights k J I₀)
  (st : J → J → J → Finset I₀)

/-- The states of a face of the union are those of the face of the system. -/
theorem stateSet_imageSystem (χ : imageSet j → J) (c : ι) {v : V c}
    (hv : v ∈ (T c).faceCentres) :
    stateSet (imageSystem T j hj) st χ (toImage j c v) =
      stateSet (T c) st (χ ∘ toImage j c) v := by
  obtain ⟨t, i, rfl⟩ := (T c).mem_faceCentres.1 hv
  refine (congrArg _ (faceCentre_imageSystem T j hj c t i).symm).trans
    ((stateSet_faceCentre (imageSystem T j hj) st χ (imageIndex T ⟨c, t⟩) i).trans ?_)
  have he : ∀ a b, χ ((imageSystem T j hj).edgeCentre (imageIndex T ⟨c, t⟩) a b) =
      (χ ∘ toImage j c) ((T c).edgeCentre t a b) := fun a b =>
    congrArg χ (edgeCentre_imageSystem T j hj c t a b)
  rw [stateSet_faceCentre (T c) st]
  exact congr (congr (congrArg st (he _ _)) (he _ _)) (he _ _)

/-- The weights of the union are those of the systems. -/
theorem prod_cellWeight_imageSystem (χ : imageSet j → J) (s : imageSet j → I₀) :
    ∏ u, cellWeight (imageSystem T j hj) gp gn u χ s =
      ∏ c, ∏ t, cellWeight (T c) gp gn t (χ ∘ toImage j c) (s ∘ toImage j c) := by
  rw [← Fintype.prod_sigma' fun c (t : Fin (T c).card) =>
    cellWeight (T c) gp gn t (χ ∘ toImage j c) (s ∘ toImage j c)]
  refine (Fintype.prod_equiv (imageIndex T) _ _ fun x => ?_).symm
  obtain ⟨c, t⟩ := x
  have hp : (imageSystem T j hj).positive (imageIndex T ⟨c, t⟩) = (T c).positive t :=
    congrArg (fun x : Σ c, Fin (T c).card => (T x.1).positive x.2)
      ((imageIndex T).symm_apply_apply ⟨c, t⟩)
  simp only [cellWeight, edgeCentre_imageSystem, faceCentre_imageSystem, hp, comp_apply]

variable {G : Type w'} [Group G] {B : Set W} {ρ : PathDegree W G}
  {ρ₂ : PathDegree (imageSet j) G} {ρc : ∀ c, PathDegree (V c) G}

/-- The labels of the union have the degrees of the systems, read in a larger glued system. -/
theorem colourDeg_imageSystem (hT : ∀ c, (T c).IsGlued) {U : TetraSystem W B} (hU : U.IsGlued)
    {ι₂ : Fin (imageSystem T j hj).card → Fin U.card}
    (h₂ : IsPart (imageSystem T j hj) U ⟨Subtype.val, continuous_subtype_val⟩ ι₂)
    (hρ₂ : ∀ {x y : imageSet j} (p : Path x y),
      ρ₂.deg p = ρ.deg (p.map continuous_subtype_val))
    (hρc : ∀ (c) {x y : V c} (p : Path x y), (ρc c).deg p = ρ.deg (p.map (j c).continuous))
    (c : ι) {v : V c} (hv : v ∈ (T c).edgeCentres) :
    colourDeg ρ₂ (imageSystem T j hj) (toImage j c v) = colourDeg (ρc c) (T c) v := by
  obtain ⟨t, a, b, hab, rfl⟩ := (T c).mem_edgeCentres.1 hv
  obtain ⟨u, hu⟩ : ∃ u : Fin (imageSystem T j hj).card,
      ∀ y, (imageSystem T j hj).cell u y = toImage j c ((T c).cell t y) :=
    ⟨imageIndex T ⟨c, t⟩, fun y => congrArg
      (fun f : C(stdSimplex ℝ (Fin 4), imageSet j) => f y) (imageCell_index T j c t)⟩
  have he : (imageSystem T j hj).edgeCentre u a b = toImage j c ((T c).edgeCentre t a b) :=
    hu _
  rw [← he, ← h₂.colourDeg_eq hρ₂ hU ((imageSystem T j hj).mem_edgeCentres.2 ⟨u, a, b, hab, rfl⟩),
    ← h₂.edgeCentre_eq, colourDeg_edgeCentre ρ U hU hab,
    colourDeg_edgeCentre (ρc c) (T c) (hT c) hab, hρc]
  refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
  show _ = j c ((T c).edge t b a s)
  rw [edge_apply, edge_apply, h₂.cell_eq, hu]
  rfl

end Centres

variable {W W₁ : Type} [TopologicalSpace W] [TopologicalSpace W₁] {B : Set W} {B₁ : Set W₁}
  {ι : Type} [Fintype ι] {V : ι → Type} [∀ c, TopologicalSpace (V c)] {Bc : ∀ c, Set (V c)}
  {T₁ : TetraSystem W₁ B₁} {i₁ : C(W₁, W)} (T : ∀ c, TetraSystem (V c) (Bc c)) (j : ∀ c, C(V c, W))
  (hj : IsAlone T j) {G : Type w'} [Group G] {ρ : PathDegree W G}
  {ρ₂ : PathDegree (imageSet j) G} {ρc : ∀ c, PathDegree (V c) G} {k : Type*} [Field k]
  {J I₀ : Type*} (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀)
  (d : J → k) (q : k) [Nonempty J] [Nonempty I₀]

/-- **The functional of systems that meet only at middles of the first part is the product of
their sums over their own middles.** -/
theorem transferFunctional_imageSystem (hT : ∀ c, (T c).IsGlued) {U : TetraSystem W B}
    (hU : U.IsGlued) {ι₂ : Fin (imageSystem T j hj).card → Fin U.card}
    (h₂ : IsPart (imageSystem T j hj) U ⟨Subtype.val, continuous_subtype_val⟩ ι₂)
    (hρ₂ : ∀ {x y : imageSet j} (p : Path x y),
      ρ₂.deg p = ρ.deg (p.map continuous_subtype_val))
    (hρc : ∀ (c) {x y : V c} (p : Path x y), (ρc c).deg p = ρ.deg (p.map (j c).continuous))
    (hi₁ : Injective i₁) (hq : q ≠ 0) (hd : ∀ a, ∀ l ∈ col a, d l ≠ 0)
    (inner : ∀ c, Set (V c))
    (hsep : ∀ c v c' v', v ∉ inner c → j c v = j c' v' → (⟨c, v⟩ : Σ c, V c) = ⟨c', v'⟩)
    (hinV : ∀ c, ∀ v ∈ (T c).vertexPoints,
      j c v ∈ T₁.vertexPoints.image i₁ ↔ v ∈ inner c)
    (hinE : ∀ c, ∀ v ∈ (T c).edgeCentres, j c v ∈ T₁.edgeCentres.image i₁ ↔ v ∈ inner c)
    (hinF : ∀ c, ∀ v ∈ (T c).faceCentres, j c v ∈ T₁.faceCentres.image i₁ ↔ v ∈ inner c)
    {f : ∀ c, (V c → J) → (V c → I₀) → k}
    (hf : ∀ c ⦃χ χ' s s'⦄, EqOn χ χ' ↑(T c).edgeCentres → EqOn s s' ↑(T c).faceCentres →
      f c χ s = f c χ' s')
    {χ : W₁ → J} {s : W₁ → I₀} (κ₀ : ∀ c, V c → J) (τ₀ : ∀ c, V c → I₀)
    (hκ₀ : ∀ c, ∀ x ∈ T₁.edgeCentres, ∀ v ∈ (T c).edgeCentres, j c v = i₁ x → κ₀ c v = χ x)
    (hτ₀ : ∀ c, ∀ x ∈ T₁.faceCentres, ∀ v ∈ (T c).faceCentres, j c v = i₁ x → τ₀ c v = s x)
    (hχ : ∀ c, ∀ v ∈ (T c).edgeCentres, v ∈ inner c →
      κ₀ c v ∈ col (colourDeg (ρc c) (T c) v))
    (hs : ∀ c (κ : V c → J), (∀ v ∈ (T c).edgeCentres, v ∈ inner c → κ v = κ₀ c v) →
      ∀ v ∈ (T c).faceCentres, v ∈ inner c → τ₀ c v ∈ stateSet (T c) st κ v) :
    transferFunctional T₁ (imageSystem T j hj) i₁ ⟨Subtype.val, continuous_subtype_val⟩ ρ₂
        gp gn col st d q
        (fun χ s => ∏ c, f c (χ ∘ toImage j c) (s ∘ toImage j c)) χ s =
      ∏ c, q⁻¹ ^ ((T c).vertexPoints.filter fun v => v ∉ inner c).card *
        assignSum (fun p => col (colourDeg (ρc c) (T c) p))
          ((T c).edgeCentres.filter fun v => v ∉ inner c) (κ₀ c) fun κ =>
          (∏ p ∈ (T c).edgeCentres.filter fun v => v ∉ inner c, d (κ p)) *
            assignSum (stateSet (T c) st κ) ((T c).faceCentres.filter fun v => v ∉ inner c)
              (τ₀ c) fun r => f c κ r * ∏ t, cellWeight (T c) gp gn t κ r := by
  set i₂ : C(imageSet j, W) := ⟨Subtype.val, continuous_subtype_val⟩
  -- a point away from the first part has one source
  have hone : ∀ {c c' : ι} {v : V c} {v' : V c'}, v ∉ inner c →
      toImage j c v = toImage j c' v' → (⟨c, v⟩ : Σ c, V c) = ⟨c', v'⟩ := fun hv e =>
    hsep _ _ _ _ hv (congrArg Subtype.val e)
  have hinj : ∀ c (x : V c), ∀ y, y ∉ inner c → toImage j c x = toImage j c y → x = y :=
    fun c x y hy e => (eq_of_heq (Sigma.mk.inj (hone hy e.symm)).2).symm
  -- the parts of the sets of middles away from the first part
  have hsplit : ∀ (P : ∀ c, Finset (V c)) (A : Finset W),
      (∀ c, ∀ v ∈ P c, j c v ∈ A ↔ v ∈ inner c) →
      (Finset.univ.biUnion fun c => (P c).image (toImage j c)).filter (fun y => i₂ y ∉ A) =
        Finset.univ.biUnion fun c => ((P c).filter fun v => v ∉ inner c).image (toImage j c) := by
    intro P A hA
    rw [Finset.filter_biUnion]
    refine Finset.biUnion_congr rfl fun c _ => ?_
    rw [Finset.filter_image]
    exact congrArg _ (Finset.filter_congr fun v hv => not_congr (hA c v hv))
  have hoff : ∀ (P : ∀ c, Finset (V c)) {c c' : ι} (v : V c), c' ≠ c →
      toImage j c v ∉ ((P c').filter fun v => v ∉ inner c').image (toImage j c') := by
    intro P c c' v hne h
    obtain ⟨v', hv', e⟩ := Finset.mem_image.1 h
    exact hne (Sigma.mk.inj (hone (Finset.mem_filter.1 hv').2 e)).1
  have hdisj : ∀ P : ∀ c, Finset (V c), (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      fun c => ((P c).filter fun v => v ∉ inner c).image (toImage j c) := fun P c _ c' _ hne =>
    Finset.disjoint_left.2 fun x hx hx' => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      exact hoff P v hne.symm hx'
  -- the values on the union
  set χ₂ : imageSet j → J := fun y =>
    if h : ∃ p : Σ c, V c, p.2 ∉ inner p.1 ∧ toImage j p.1 p.2 = y then
      κ₀ h.choose.1 h.choose.2
    else extend i₁ χ (fun _ => Classical.arbitrary J) y.1 with hχ₂
  set s₂ : imageSet j → I₀ := fun y =>
    if h : ∃ p : Σ c, V c, p.2 ∉ inner p.1 ∧ toImage j p.1 p.2 = y then
      τ₀ h.choose.1 h.choose.2
    else extend i₁ s (fun _ => Classical.arbitrary I₀) y.1 with hs₂
  have hnone : ∀ {y : imageSet j} {c : ι} {v : V c}, v ∈ inner c → toImage j c v = y →
      ¬∃ p : Σ c, V c, p.2 ∉ inner p.1 ∧ toImage j p.1 p.2 = y := by
    rintro y c v hv rfl ⟨⟨c', v'⟩, hv', e⟩
    cases hone hv' e
    exact hv' hv
  have hκE : ∀ c, ∀ v ∈ (T c).edgeCentres, χ₂ (toImage j c v) = κ₀ c v := by
    intro c v hv
    by_cases hin : v ∈ inner c
    · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 ((hinE c v hv).2 hin)
      simp only [hχ₂, dif_neg (hnone hin rfl)]
      exact ((congrArg _ e.symm).trans (hi₁.extend_apply _ _ _)).trans (hκ₀ c x hx v hv e.symm).symm
    · have h : ∃ p : Σ c, V c, p.2 ∉ inner p.1 ∧ toImage j p.1 p.2 = toImage j c v :=
        ⟨⟨c, v⟩, hin, rfl⟩
      simp only [hχ₂, dif_pos h]
      exact congrArg (fun p : Σ c, V c => κ₀ p.1 p.2) (hone h.choose_spec.1 h.choose_spec.2)
  have hτF : ∀ c, ∀ v ∈ (T c).faceCentres, s₂ (toImage j c v) = τ₀ c v := by
    intro c v hv
    by_cases hin : v ∈ inner c
    · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 ((hinF c v hv).2 hin)
      simp only [hs₂, dif_neg (hnone hin rfl)]
      exact ((congrArg _ e.symm).trans (hi₁.extend_apply _ _ _)).trans (hτ₀ c x hx v hv e.symm).symm
    · have h : ∃ p : Σ c, V c, p.2 ∉ inner p.1 ∧ toImage j p.1 p.2 = toImage j c v :=
        ⟨⟨c, v⟩, hin, rfl⟩
      simp only [hs₂, dif_pos h]
      exact congrArg (fun p : Σ c, V c => τ₀ p.1 p.2) (hone h.choose_spec.1 h.choose_spec.2)
  have hmemE : ∀ c, ∀ v ∈ (T c).edgeCentres,
      toImage j c v ∈ (imageSystem T j hj).edgeCentres := fun c v hv => by
    rw [edgeCentres_imageSystem]
    exact Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ hv⟩
  have hmemF : ∀ c, ∀ v ∈ (T c).faceCentres,
      toImage j c v ∈ (imageSystem T j hj).faceCentres := fun c v hv => by
    rw [faceCentres_imageSystem]
    exact Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ hv⟩
  rw [transferFunctional_eq_sdiff gp gn col st d q hi₁ (i₂ := i₂) Subtype.val_injective hq hd
    (fun κ κ' h x hx => stateSet_congr_edgeCentres st h hx)
    (Φ₂ := fun χ s => ∏ c, f c (χ ∘ toImage j c) (s ∘ toImage j c))
    (fun χ χ' s s' h h' => Finset.prod_congr rfl fun c _ =>
      hf c (fun v hv => h (hmemE c v hv)) fun v hv => h' (hmemF c v hv))
    (fun χ χ' s s' h h' => prod_cellWeight_congr_centres gp gn h h') χ₂ s₂]
  rotate_left
  · intro x hx y hy e
    rw [edgeCentres_imageSystem] at hy
    obtain ⟨c, -, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    exact (hκE c v hv).trans (hκ₀ c x hx v hv e)
  · intro x hx y hy e
    rw [faceCentres_imageSystem] at hy
    obtain ⟨c, -, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    exact (hτF c v hv).trans (hτ₀ c x hx v hv e)
  · intro y hy hy'
    rw [edgeCentres_imageSystem] at hy
    obtain ⟨c, -, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    rw [hκE c v hv, colourDeg_imageSystem T j hj hT hU h₂ hρ₂ hρc c hv]
    exact hχ c v hv ((hinE c v hv).1 hy')
  · intro κ hκ y hy hy'
    rw [faceCentres_imageSystem] at hy
    obtain ⟨c, -, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    rw [hτF c v hv, stateSet_imageSystem T j hj st κ c hv]
    exact hs c _ (fun w hw hin => (hκ _ (hmemE c w hw) ((hinE c w hw).2 hin)).trans (hκE c w hw))
      v hv ((hinF c v hv).1 hy')
  rw [vertexPoints_imageSystem, edgeCentres_imageSystem, faceCentres_imageSystem,
    hsplit _ _ hinV, hsplit _ _ hinE, hsplit _ _ hinF, Finset.card_biUnion (hdisj _),
    Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun c _ => congrArg _ (Finset.card_image_of_injOn
      fun x _ y hy e => hinj c x y (Finset.mem_filter.1 hy).2 e)
  -- the factor of one system
  let H : ∀ c, (V c → J) → k := fun c κ =>
    (∏ p ∈ (T c).edgeCentres.filter fun v => v ∉ inner c, d (κ p)) *
      assignSum (stateSet (T c) st κ) ((T c).faceCentres.filter fun v => v ∉ inner c)
        (τ₀ c) fun r => f c κ r * ∏ t, cellWeight (T c) gp gn t κ r
  have hH : ∀ c ⦃κ κ'⦄, EqOn κ κ' ↑(T c).edgeCentres → H c κ = H c κ' := by
    intro c κ κ' h
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp =>
      congrArg d (h (Finset.mem_filter.1 hp).1)) ?_
    refine Eq.trans (assignSum_congr_col (fun x hx =>
      stateSet_congr_edgeCentres st h (Finset.mem_filter.1 hx).1) _ _) ?_
    exact assignSum_congr fun r _ _ => congrArg₂ (· * ·) (hf c h fun _ _ => rfl)
      (prod_cellWeight_congr_centres gp gn h fun _ _ => rfl)
  refine Eq.trans (assignSum_congr (F' := fun κ => ∏ c, H c (κ ∘ toImage j c)) fun κ _ _ => ?_) ?_
  · rw [Finset.prod_biUnion (hdisj _), Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => Finset.prod_image
      fun x _ y hy e => hinj c x y (Finset.mem_filter.1 hy).2 e) ?_
    refine Eq.trans (assignSum_congr (F' := fun r => ∏ c, f c (κ ∘ toImage j c) (r ∘ toImage j c) *
      ∏ t, cellWeight (T c) gp gn t (κ ∘ toImage j c) (r ∘ toImage j c)) fun r _ _ => ?_) ?_
    · rw [Finset.prod_mul_distrib, prod_cellWeight_imageSystem]
    exact assignSum_biUnion_image_prod (A := fun c => (T c).faceCentres)
      (col' := fun c => stateSet (T c) st (κ ∘ toImage j c))
      (g := fun c r => f c (κ ∘ toImage j c) r *
        ∏ t, cellWeight (T c) gp gn t (κ ∘ toImage j c) r)
      (fun c v hv c' v' e => hone (Finset.mem_filter.1 hv).2 e)
      (fun c v hv => stateSet_imageSystem T j hj st κ c (Finset.mem_filter.1 hv).1)
      (fun c v hv _ => hτF c v hv) fun c r r' h =>
        congrArg₂ (· * ·) (hf c (fun _ _ => rfl) h)
          (prod_cellWeight_congr_centres gp gn (fun _ _ => rfl) h)
  exact assignSum_biUnion_image_prod (A := fun c => (T c).edgeCentres) (g := H)
    (fun c v hv c' v' e => hone (Finset.mem_filter.1 hv).2 e)
    (fun c v hv => congrArg col
      (colourDeg_imageSystem T j hj hT hU h₂ hρ₂ hρc c (Finset.mem_filter.1 hv).1))
    (fun c v hv _ => hκE c v hv) hH

end FieldTheoryResults.RimSystem

end
