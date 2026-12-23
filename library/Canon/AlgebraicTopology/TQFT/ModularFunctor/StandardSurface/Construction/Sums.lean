import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Circle

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction
open StandardSurfaceConstruction.Circle

namespace Sums

section SumTri

variable {V ι V' ι' : Type} (K : Tri V ι) (K' : Tri V' ι')

lemma vec3 {α : Type} (F : Fin 3 → α) : ![F 0, F 1, F 2] = F := by
  funext i; fin_cases i <;> rfl

lemma comp3 {α β : Type} (h : α → β) (a b c : α) : h ∘ ![a, b, c] = ![h a, h b, h c] := by
  funext i; fin_cases i <;> rfl

lemma pos3 {x y z : V ⊕ V'} : (K.sum K').pos ![x, y, z] ↔
    (∃ a b c, x = Sum.inl a ∧ y = Sum.inl b ∧ z = Sum.inl c ∧ K.pos ![a, b, c]) ∨
    ∃ a b c, x = Sum.inr a ∧ y = Sum.inr b ∧ z = Sum.inr c ∧ K'.pos ![a, b, c] := by
  constructor
  · rintro (⟨g, hg, e⟩ | ⟨g, hg, e⟩)
    · exact Or.inl ⟨g 0, g 1, g 2, congrFun e 0, congrFun e 1, congrFun e 2, by rwa [vec3]⟩
    · exact Or.inr ⟨g 0, g 1, g 2, congrFun e 0, congrFun e 1, congrFun e 2, by rwa [vec3]⟩
  · rintro (⟨a, b, c, rfl, rfl, rfl, h⟩ | ⟨a, b, c, rfl, rfl, rfl, h⟩)
    · exact Or.inl ⟨![a, b, c], h, (comp3 _ _ _ _).symm⟩
    · exact Or.inr ⟨![a, b, c], h, (comp3 _ _ _ _).symm⟩

lemma pos3_inl {a b c : V} :
    (K.sum K').pos ![Sum.inl a, Sum.inl b, Sum.inl c] ↔ K.pos ![a, b, c] := by
  rw [pos3]; simp

lemma pos3_inr {a b c : V'} :
    (K.sum K').pos ![Sum.inr a, Sum.inr b, Sum.inr c] ↔ K'.pos ![a, b, c] := by
  rw [pos3]; simp

lemma pos_inl0 {a : V} {y z : V ⊕ V'} : (K.sum K').pos ![Sum.inl a, y, z] ↔
    ∃ p q, y = Sum.inl p ∧ z = Sum.inl q ∧ K.pos ![a, p, q] := by
  rw [pos3]; simp

lemma pos_inr0 {a : V'} {y z : V ⊕ V'} : (K.sum K').pos ![Sum.inr a, y, z] ↔
    ∃ p q, y = Sum.inr p ∧ z = Sum.inr q ∧ K'.pos ![a, p, q] := by
  rw [pos3]; simp

lemma pos_inl12 {x : V ⊕ V'} {p q : V} : (K.sum K').pos ![x, Sum.inl p, Sum.inl q] ↔
    ∃ a, x = Sum.inl a ∧ K.pos ![a, p, q] := by
  rw [pos3]; simp

lemma pos_inr12 {x : V ⊕ V'} {p q : V'} : (K.sum K').pos ![x, Sum.inr p, Sum.inr q] ↔
    ∃ a, x = Sum.inr a ∧ K'.pos ![a, p, q] := by
  rw [pos3]; simp

lemma eqvGen_map {α β : Type} (f : α → β) {r : α → α → Prop} {s : β → β → Prop}
    (h : ∀ a b, r a b → s (f a) (f b)) {a b : α} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) := by
  induction hab with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (h x y hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

lemma link_inl {a : V} {p : V ⊕ V'}
    (h : ∃ x, (K.sum K').pos ![Sum.inl a, p, x] ∨ (K.sum K').pos ![Sum.inl a, x, p]) :
    ∃ p₀, p = Sum.inl p₀ ∧ ∃ x, K.pos ![a, p₀, x] ∨ K.pos ![a, x, p₀] := by
  obtain ⟨x, hx | hx⟩ := h
  · obtain ⟨p₀, x₀, rfl, -, h⟩ := (pos_inl0 K K').1 hx
    exact ⟨p₀, rfl, x₀, Or.inl h⟩
  · obtain ⟨x₀, p₀, -, rfl, h⟩ := (pos_inl0 K K').1 hx
    exact ⟨p₀, rfl, x₀, Or.inr h⟩

lemma link_inr {a : V'} {p : V ⊕ V'}
    (h : ∃ x, (K.sum K').pos ![Sum.inr a, p, x] ∨ (K.sum K').pos ![Sum.inr a, x, p]) :
    ∃ p₀, p = Sum.inr p₀ ∧ ∃ x, K'.pos ![a, p₀, x] ∨ K'.pos ![a, x, p₀] := by
  obtain ⟨x, hx | hx⟩ := h
  · obtain ⟨p₀, x₀, rfl, -, h⟩ := (pos_inr0 K K').1 hx
    exact ⟨p₀, rfl, x₀, Or.inl h⟩
  · obtain ⟨x₀, p₀, -, rfl, h⟩ := (pos_inr0 K K').1 hx
    exact ⟨p₀, rfl, x₀, Or.inr h⟩

end SumTri

end Sums

theorem sumGood : SumGood := by
  intro V ι V' ι' K K' hK hK'
  constructor
  · rintro f (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact Sum.inl_injective.comp (hK.inj g hg)
    · exact Sum.inr_injective.comp (hK'.inj g hg)
  · rintro f (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact Or.inl ⟨g ∘ finRotate 3, hK.cyc g hg, rfl⟩
    · exact Or.inr ⟨g ∘ finRotate 3, hK'.cyc g hg, rfl⟩
  · rintro f (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) (⟨g', hg', e⟩ | ⟨g', hg', e⟩)
    · have : g ∘ Equiv.swap 0 1 = g' := funext fun i => Sum.inl_injective (congrFun e i)
      exact hK.asym g hg (this ▸ hg')
    · exact absurd (congrFun e 0) (by simp)
    · exact absurd (congrFun e 0) (by simp)
    · have : g ∘ Equiv.swap 0 1 = g' := funext fun i => Sum.inr_injective (congrFun e i)
      exact hK'.asym g hg (this ▸ hg')
  · intro a b p q h₁ h₂
    rcases (Sums.pos3 K K').1 h₁ with ⟨a, p, q, rfl, rfl, rfl, h⟩ | ⟨a, p, q, rfl, rfl, rfl, h⟩
    · obtain ⟨b, rfl, h'⟩ := (Sums.pos_inl12 K K').1 h₂
      rw [hK.opp a b p q h h']
    · obtain ⟨b, rfl, h'⟩ := (Sums.pos_inr12 K K').1 h₂
      rw [hK'.opp a b p q h h']
  · rintro (a | a)
    · obtain ⟨p, q, h⟩ := hK.cover a
      exact ⟨Sum.inl p, Sum.inl q, (Sums.pos3_inl K K').2 h⟩
    · obtain ⟨p, q, h⟩ := hK'.cover a
      exact ⟨Sum.inr p, Sum.inr q, (Sums.pos3_inr K K').2 h⟩
  · rintro (a | a) p q hp hq
    · obtain ⟨p, rfl, hp'⟩ := Sums.link_inl K K' hp
      obtain ⟨q, rfl, hq'⟩ := Sums.link_inl K K' hq
      exact Sums.eqvGen_map Sum.inl (fun _ _ h => (Sums.pos3_inl K K').2 h) (hK.link a p q hp' hq')
    · obtain ⟨p, rfl, hp'⟩ := Sums.link_inr K K' hp
      obtain ⟨q, rfl, hq'⟩ := Sums.link_inr K K' hq
      exact Sums.eqvGen_map Sum.inr (fun _ _ h => (Sums.pos3_inr K K').2 h) (hK'.link a p q hp' hq')
  · rintro (i | i) m
    · obtain ⟨⟨a, ha⟩, hb⟩ := hK.bd_edge i m
      refine ⟨⟨Sum.inl a, (Sums.pos3_inl K K').2 ha⟩, fun b h => ?_⟩
      obtain ⟨b, rfl, h'⟩ := (Sums.pos_inl12 K K').1 h
      exact hb b h'
    · obtain ⟨⟨a, ha⟩, hb⟩ := hK'.bd_edge i m
      refine ⟨⟨Sum.inr a, (Sums.pos3_inr K K').2 ha⟩, fun b h => ?_⟩
      obtain ⟨b, rfl, h'⟩ := (Sums.pos_inr12 K K').1 h
      exact hb b h'
  · intro a p q h hn
    rcases (Sums.pos3 K K').1 h with ⟨a, p, q, rfl, rfl, rfl, h'⟩ | ⟨a, p, q, rfl, rfl, rfl, h'⟩
    · obtain ⟨i, m, rfl, rfl⟩ :=
        hK.bd_all a p q h' fun b hb => hn (Sum.inl b) ((Sums.pos3_inl K K').2 hb)
      exact ⟨Sum.inl i, m, rfl, rfl⟩
    · obtain ⟨i, m, rfl, rfl⟩ :=
        hK'.bd_all a p q h' fun b hb => hn (Sum.inr b) ((Sums.pos3_inr K K').2 hb)
      exact ⟨Sum.inr i, m, rfl, rfl⟩
  · rintro ⟨i | i, m⟩ ⟨j | j, n⟩ h
    · have := hK.bd_inj (a₁ := (i, m)) (a₂ := (j, n)) (Sum.inl_injective h)
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    · exact absurd h (by simp [Tri.sum])
    · exact absurd h (by simp [Tri.sum])
    · have := hK'.bd_inj (a₁ := (i, m)) (a₂ := (j, n)) (Sum.inr_injective h)
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]

namespace Sums

open Geometry Geometry.SimplicialComplex

/-- the vertex `e j = δ_j` of the standard simplex in `Fin n →₀ ℝ` -/
abbrev e {n : ℕ} (j : Fin n) : Fin n →₀ ℝ := Finsupp.single j 1

lemma exists_image_e_of_mem_stdSimplexBoundary_two {t : Finset (Fin 3 →₀ ℝ)}
    (ht : t ∈ (stdSimplexBoundary 2).faces) :
    ∃ s : Finset (Fin 3), s.image e = t ∧ s.Nonempty ∧ s ≠ Finset.univ :=
  let ⟨s, hs, h⟩ := ht; ⟨s, h, hs⟩

/-- the normal form of a point of `|∂Δ²|` -/
def NF (v : Fin 3 →₀ ℝ) : Prop :=
  (∀ k, 0 ≤ v k) ∧ v 0 + v 1 + v 2 = 1 ∧ (v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0)

lemma nf_of_mem (v : Fin 3 →₀ ℝ) (hv : v ∈ (stdSimplexBoundary 2).space) : NF v := by
  obtain ⟨t, ht, hx⟩ := mem_space_iff.1 hv
  obtain ⟨s, rfl, -, hs⟩ := exists_image_e_of_mem_stdSimplexBoundary_two ht
  obtain ⟨k, hk⟩ : ∃ k, k ∉ s := by
    by_contra h
    push Not at h
    exact hs (Finset.eq_univ_iff_forall.2 h)
  let C : Set (Fin 3 →₀ ℝ) := {w | (∀ k, 0 ≤ w k) ∧ w 0 + w 1 + w 2 = 1 ∧ w k = 0}
  have hC : Convex ℝ C := by
    rintro a ⟨ha0, ha1, ha2⟩ b ⟨hb0, hb1, hb2⟩ θ φ hθ hφ hθφ
    refine ⟨fun j => ?_, ?_, ?_⟩
    · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      have := ha0 j; have := hb0 j; positivity
    · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      linear_combination θ * ha1 + φ * hb1 + hθφ
    · simp [ha2, hb2]
  have hsub : ((s.image e : Finset _) : Set (Fin 3 →₀ ℝ)) ⊆ C := by
    rw [Finset.coe_image]
    rintro _ ⟨j, hj, rfl⟩
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    refine ⟨fun i => ?_, ?_, ?_⟩
    · simp only [e, Finsupp.single_apply]; split_ifs <;> norm_num
    · fin_cases j <;> simp [e]
    · simp [e, hjk]
  obtain ⟨h0, h1, h2⟩ := convexHull_min hsub hC hx
  refine ⟨h0, h1, ?_⟩
  fin_cases k
  · exact Or.inl h2
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h2)

lemma ang_mem (x : stdPLCircle) : ang x ∈ Ico (0 : ℝ) 3 := by
  obtain ⟨h0, h1, h⟩ := nf_of_mem _ x.2
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2
  unfold ang
  split_ifs with c2 c0
  · exact ⟨a1, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · have c1 : (x : Fin 3 →₀ ℝ) 1 = 0 := by tauto
    have : 0 < (x : Fin 3 →₀ ℝ) 2 := lt_of_le_of_ne a2 (Ne.symm c2)
    exact ⟨by linarith, by linarith⟩

lemma quarter (x : stdPLCircle) :
    ∃ m : Fin 4, ((m : ℕ) : ℝ) ≤ 4 * ang x / 3 ∧ 4 * ang x / 3 ≤ (m : ℕ) + 1 := by
  obtain ⟨h0, h3⟩ := ang_mem x
  have t0 : 0 ≤ 4 * ang x / 3 := by positivity
  have t4 : 4 * ang x / 3 < 4 := by linarith
  exact ⟨⟨⌊4 * ang x / 3⌋₊, (Nat.floor_lt t0).2 (by exact_mod_cast t4)⟩, Nat.floor_le t0,
    (Nat.lt_floor_add_one _).le⟩

section Real

variable {V ι : Type} [Fintype V] {K : Tri V ι} {Y : ExtendedSurface}

/-- the barycentric weights of the point `∑ xᵢ • f i` -/
def wt (f : Fin 3 → V) (x : Fin 3 → ℝ) (a : V) : ℝ := ∑ i, if f i = a then x i else 0

lemma sum_wt_smul {M : Type} [AddCommGroup M] [Module ℝ M] (f : Fin 3 → V) (x : Fin 3 → ℝ)
    (g : V → M) : ∑ a, wt f x a • g a = ∑ i, x i • g (f i) := by
  simp only [wt, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

lemma sum_wt (f : Fin 3 → V) (x : Fin 3 → ℝ) : ∑ a, wt f x a = ∑ i, x i := by
  simpa using sum_wt_smul f x (fun _ => (1 : ℝ))

lemma isPt_wt (R : Rz K Y) (f : Fin 3 → V) (x : stdPLTriangle) (z : Y.carrier)
    (h : (Y.pl.homeo.symm z : EuclideanSpace ℝ (Fin Y.pl.N)) =
      ∑ i, (x : Fin 3 → ℝ) i • R.vtx (f i)) : R.IsPt z (wt f x) := by
  refine ⟨fun a => Finset.sum_nonneg fun i _ => ?_, ?_, ?_⟩
  · split_ifs
    · exact x.2.1 i
    · exact le_rfl
  · rw [sum_wt]; exact x.2.2
  · rw [h, sum_wt_smul]

omit [Fintype V] in
lemma wt_inl {V' : Type} (g : Fin 3 → V) (x : Fin 3 → ℝ) :
    Sum.elim (wt g x) (0 : V' → ℝ) = wt (Sum.inl ∘ g) x := by
  funext v; cases v <;> simp [wt]

omit [Fintype V] in
lemma wt_inr {V' : Type} [Fintype V'] (g : Fin 3 → V') (x : Fin 3 → ℝ) :
    Sum.elim (0 : V → ℝ) (wt g x) = wt (Sum.inr ∘ g) x := by
  funext v; cases v <;> simp [wt]

lemma isPt2 (R : Rz K Y) (z : Y.carrier) (p q : V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h : (Y.pl.homeo.symm z : EuclideanSpace ℝ (Fin Y.pl.N)) =
      a • R.vtx p + b • R.vtx q) : R.IsPt z (Pi.single p a + Pi.single q b) := by
  refine ⟨fun v => ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> linarith
  · simp [Finset.sum_add_distrib, hab]
  · rw [h]; simp [Finset.sum_add_distrib, add_smul, Pi.single_apply, ite_smul]

omit [Fintype V] in
lemma mem_space (R : Rz K Y) {f : Fin 3 → V} (hf : K.pos f) (x : stdPLTriangle) :
    ∑ i, (x : Fin 3 → ℝ) i • R.vtx (f i) ∈ Y.pl.complex.space := by
  rw [mem_space_iff]
  refine ⟨Finset.univ.image (R.vtx ∘ f),
    (R.faces _).2 ⟨Finset.univ_nonempty.image _, f, hf, subset_rfl⟩, ?_⟩
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => x.2.1 i) x.2.2 fun i _ =>
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- the affine chart of the positive triangle `f` -/
def cht (R : Rz K Y) (f : Fin 3 → V) (hf : K.pos f) : C(stdPLTriangle, Y.carrier) :=
  ⟨fun x => Y.pl.homeo ⟨_, mem_space R hf x⟩, Y.pl.homeo.continuous.comp
    (Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _)⟩

omit [Fintype V] in
lemma cht_apply (R : Rz K Y) (f : Fin 3 → V) (hf : K.pos f) (x : stdPLTriangle) :
    (Y.pl.homeo.symm (cht R f hf x) : EuclideanSpace ℝ (Fin Y.pl.N)) =
      ∑ i, (x : Fin 3 → ℝ) i • R.vtx (f i) := by
  simp [cht]

end Real

/-- the homothety `x ↦ (1 - s) p + s x` of `Δ²` -/
def hom (p : stdPLTriangle) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    C(stdPLTriangle, stdPLTriangle) :=
  ⟨fun x => ⟨(1 - s) • (p : Fin 3 → ℝ) + s • (x : Fin 3 → ℝ),
    convex_stdSimplex ℝ (Fin 3) p.2 x.2 (by linarith) h0 (by ring)⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

end Sums

theorem sumEx : RealFacts → SumGood → Shrink → SumEx := by
  intro hRF hSG _ V ι V' ι' _ _ K K' Y Y' W R R' RW hK hK'
  have hKS := hSG V ι V' ι' K K' hK hK'
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := hRF V ι K Y R hK
  obtain ⟨G1, G2, G3, G4, G5, G6⟩ := hRF V' ι' K' Y' R' hK'
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hRF (V ⊕ V') (ι ⊕ ι') (K.sum K') W RW hKS
  have ex₁ : ∀ y : Y.carrier, ∃ z : W.carrier, ∀ w, R.IsPt y w → RW.IsPt z (Sum.elim w 0) := by
    intro y
    obtain ⟨w, f, hw, hf, hs⟩ := F1 y
    obtain ⟨z, hz⟩ := H2 (Sum.elim w 0) (Sum.inl ∘ f)
      (by rintro (a | a); exacts [hw.1 a, le_rfl])
      (by rw [Fintype.sum_sum_type]; simpa using hw.2.1) (Or.inl ⟨f, hf, rfl⟩)
      (by
        rintro (a | a) ha
        · exact hs a fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩
        · rfl)
    exact ⟨z, fun w' hw' => by rwa [F4 y w' w hw' hw]⟩
  have ex₂ : ∀ y : Y'.carrier, ∃ z : W.carrier, ∀ w, R'.IsPt y w → RW.IsPt z (Sum.elim 0 w) := by
    intro y
    obtain ⟨w, f, hw, hf, hs⟩ := G1 y
    obtain ⟨z, hz⟩ := H2 (Sum.elim 0 w) (Sum.inr ∘ f)
      (by rintro (a | a); exacts [le_rfl, hw.1 a])
      (by rw [Fintype.sum_sum_type]; simpa using hw.2.1) (Or.inr ⟨f, hf, rfl⟩)
      (by
        rintro (a | a) ha
        · rfl
        · exact hs a fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩)
    exact ⟨z, fun w' hw' => by rwa [G4 y w' w hw' hw]⟩
  choose j₁ hj₁ using ex₁
  choose j₂ hj₂ using ex₂
  have key₁ : ∀ (g : Fin 3 → V) (x : stdPLTriangle) (y : Y.carrier) (z : W.carrier),
      (Y.pl.homeo.symm y : EuclideanSpace ℝ (Fin Y.pl.N)) =
        ∑ i, (x : Fin 3 → ℝ) i • R.vtx (g i) →
      (W.pl.homeo.symm z : EuclideanSpace ℝ (Fin W.pl.N)) =
        ∑ i, (x : Fin 3 → ℝ) i • RW.vtx (Sum.inl (g i)) → j₁ y = z := by
    intro g x y z hy hz
    refine H3 _ _ _ (hj₁ y _ (Sums.isPt_wt R g x y hy)) ?_
    rw [Sums.wt_inl]
    exact Sums.isPt_wt RW (Sum.inl ∘ g) x z hz
  have key₂ : ∀ (g : Fin 3 → V') (x : stdPLTriangle) (y : Y'.carrier) (z : W.carrier),
      (Y'.pl.homeo.symm y : EuclideanSpace ℝ (Fin Y'.pl.N)) =
        ∑ i, (x : Fin 3 → ℝ) i • R'.vtx (g i) →
      (W.pl.homeo.symm z : EuclideanSpace ℝ (Fin W.pl.N)) =
        ∑ i, (x : Fin 3 → ℝ) i • RW.vtx (Sum.inr (g i)) → j₂ y = z := by
    intro g x y z hy hz
    refine H3 _ _ _ (hj₂ y _ (Sums.isPt_wt R' g x y hy)) ?_
    rw [Sums.wt_inr]
    exact Sums.isPt_wt RW (Sum.inr ∘ g) x z hz
  have hc₁ : Continuous j₁ := F6 W.carrier j₁ fun f hf c hc => by
    have : j₁ ∘ c = Sums.cht RW (Sum.inl ∘ f) (Or.inl ⟨f, hf, rfl⟩) :=
      funext fun x => key₁ f x (c x) _ (hc x) (Sums.cht_apply _ _ _ x)
    rw [this]; exact ContinuousMap.continuous _
  have hc₂ : Continuous j₂ := G6 W.carrier j₂ fun f hf c hc => by
    have : j₂ ∘ c = Sums.cht RW (Sum.inr ∘ f) (Or.inr ⟨f, hf, rfl⟩) :=
      funext fun x => key₂ f x (c x) _ (hc x) (Sums.cht_apply _ _ _ x)
    rw [this]; exact ContinuousMap.continuous _
  have wts₁ : ∀ y : Y.carrier, ∃ w, R.IsPt y w := fun y =>
    let ⟨w, _, hw, _⟩ := F1 y; ⟨w, hw⟩
  have wts₂ : ∀ y : Y'.carrier, ∃ w, R'.IsPt y w := fun y =>
    let ⟨w, _, hw, _⟩ := G1 y; ⟨w, hw⟩
  have hJi : Function.Injective (Sum.elim j₁ j₂) := by
    rintro (y | y) (y' | y') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · obtain ⟨w, hw⟩ := wts₁ y
      obtain ⟨w', hw'⟩ := wts₁ y'
      have e := H4 _ _ _ (hj₁ y w hw) (h ▸ hj₁ y' w' hw')
      have : w = w' := funext fun a => congrFun e (Sum.inl a)
      subst this
      rw [F3 y y' w hw hw']
    · obtain ⟨w, hw⟩ := wts₁ y
      obtain ⟨w', hw'⟩ := wts₂ y'
      have e := H4 _ _ _ (hj₁ y w hw) (h ▸ hj₂ y' w' hw')
      have h0 : ∀ a, w a = 0 := fun a => congrFun e (Sum.inl a)
      have h1 := hw.2.1
      simp [h0] at h1
    · obtain ⟨w, hw⟩ := wts₂ y
      obtain ⟨w', hw'⟩ := wts₁ y'
      have e := H4 _ _ _ (hj₂ y w hw) (h ▸ hj₁ y' w' hw')
      have h0 : ∀ a, w a = 0 := fun a => congrFun e (Sum.inr a)
      have h1 := hw.2.1
      simp [h0] at h1
    · obtain ⟨w, hw⟩ := wts₂ y
      obtain ⟨w', hw'⟩ := wts₂ y'
      have e := H4 _ _ _ (hj₂ y w hw) (h ▸ hj₂ y' w' hw')
      have : w = w' := funext fun a => congrFun e (Sum.inr a)
      subst this
      rw [G3 y y' w hw hw']
  have hJs : Function.Surjective (Sum.elim j₁ j₂) := by
    intro z
    obtain ⟨w, F, hw, hF, hs⟩ := H1 z
    rcases hF with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · have hw0 : ∀ b, w (Sum.inr b) = 0 := fun b => hs _ (by rintro ⟨i, hi⟩; simp at hi)
      have hwe : Sum.elim (w ∘ Sum.inl) 0 = w := by
        funext v; cases v
        · rfl
        · simp [hw0]
      obtain ⟨y, hy⟩ := F2 (w ∘ Sum.inl) g (fun a => hw.1 _)
        (by have := hw.2.1; rw [Fintype.sum_sum_type] at this; simpa [hw0] using this) hg
        (fun a ha => hs _ (by rintro ⟨i, hi⟩; exact ha ⟨i, Sum.inl_injective hi⟩))
      refine ⟨Sum.inl y, H3 _ _ _ (hj₁ y _ hy) ?_⟩
      rw [hwe]; exact hw
    · have hw0 : ∀ b, w (Sum.inl b) = 0 := fun b => hs _ (by rintro ⟨i, hi⟩; simp at hi)
      have hwe : Sum.elim (0 : V → ℝ) (w ∘ Sum.inr) = w := by
        funext v; cases v
        · simp [hw0]
        · rfl
      obtain ⟨y, hy⟩ := G2 (w ∘ Sum.inr) g (fun a => hw.1 _)
        (by have := hw.2.1; rw [Fintype.sum_sum_type] at this; simpa [hw0] using this) hg
        (fun a ha => hs _ (by rintro ⟨i, hi⟩; exact ha ⟨i, Sum.inr_injective hi⟩))
      refine ⟨Sum.inr y, H3 _ _ _ (hj₂ y _ hy) ?_⟩
      rw [hwe]; exact hw
  let E : Y.carrier ⊕ Y'.carrier ≃ W.carrier := Equiv.ofBijective _ ⟨hJi, hJs⟩
  have hE₁ : ∀ y, E (Sum.inl y) = j₁ y := fun _ => rfl
  have hE₂ : ∀ y, E (Sum.inr y) = j₂ y := fun _ => rfl
  have chW : ∀ F (hF : (K.sum K').pos F) (c : C(stdPLTriangle, W.carrier)),
      (∀ x : stdPLTriangle, (W.pl.homeo.symm (c x) : EuclideanSpace ℝ (Fin W.pl.N)) =
        ∑ i, (x : Fin 3 → ℝ) i • RW.vtx (F i)) →
      (∃ g hg, F = Sum.inl ∘ g ∧ ∀ x, E.symm (c x) = Sum.inl (Sums.cht R g hg x)) ∨
      ∃ g hg, F = Sum.inr ∘ g ∧ ∀ x, E.symm (c x) = Sum.inr (Sums.cht R' g hg x) := by
    rintro F (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) c hc
    · exact Or.inl ⟨g, hg, rfl, fun x => E.symm_apply_eq.2
        (key₁ g x _ _ (Sums.cht_apply _ _ _ x) (hc x)).symm⟩
    · exact Or.inr ⟨g, hg, rfl, fun x => E.symm_apply_eq.2
        (key₂ g x _ _ (Sums.cht_apply _ _ _ x) (hc x)).symm⟩
  have hinv : Continuous E.symm := H6 _ E.symm fun F hF c hc => by
    rcases chW F hF c hc with ⟨g, hg, -, h⟩ | ⟨g, hg, -, h⟩
    · have : E.symm ∘ c = Sum.inl ∘ Sums.cht R g hg := funext h
      rw [this]; exact continuous_inl.comp (ContinuousMap.continuous _)
    · have : E.symm ∘ c = Sum.inr ∘ Sums.cht R' g hg := funext h
      rw [this]; exact continuous_inr.comp (ContinuousMap.continuous _)
  let e : W.carrier ≃ₜ Y.carrier ⊕ Y'.carrier :=
    { toEquiv := E.symm, continuous_toFun := hinv,
      continuous_invFun := Continuous.sumElim hc₁ hc₂ }
  have he : ∀ z y, e z = y ↔ z = E y := fun z y => E.symm_apply_eq
  refine ⟨e, fun x w hw => hj₁ x w hw, fun x w hw => hj₂ x w hw, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t
    obtain ⟨m, h1, h2⟩ := Sums.quarter t
    rw [he, hE₁]
    have hy := R.param i t m h1 h2
    have hz : (W.pl.homeo.symm (W.param (RW.idx (Sum.inl i)) t) :
        EuclideanSpace ℝ (Fin W.pl.N)) = ((m : ℕ) + 1 - 4 * ang t / 3) •
          RW.vtx (Sum.inl (K.bd i m)) + (4 * ang t / 3 - (m : ℕ)) •
            RW.vtx (Sum.inl (K.bd i (m + 1))) := RW.param (Sum.inl i) t m h1 h2
    refine (H3 _ _ _ (hj₁ _ _ (Sums.isPt2 R _ _ _ (by linarith) (by linarith) (by ring) hy))
      ?_).symm
    convert Sums.isPt2 RW _ _ _ (by linarith) (by linarith) (by ring) hz using 1
    funext v; cases v <;> simp [Pi.single_apply]
  · intro i t
    obtain ⟨m, h1, h2⟩ := Sums.quarter t
    rw [he, hE₂]
    have hy := R'.param i t m h1 h2
    have hz : (W.pl.homeo.symm (W.param (RW.idx (Sum.inr i)) t) :
        EuclideanSpace ℝ (Fin W.pl.N)) = ((m : ℕ) + 1 - 4 * ang t / 3) •
          RW.vtx (Sum.inr (K'.bd i m)) + (4 * ang t / 3 - (m : ℕ)) •
            RW.vtx (Sum.inr (K'.bd i (m + 1))) := RW.param (Sum.inr i) t m h1 h2
    refine (H3 _ _ _ (hj₂ _ _ (Sums.isPt2 R' _ _ _ (by linarith) (by linarith) (by ring) hy))
      ?_).symm
    convert Sums.isPt2 RW _ _ _ (by linarith) (by linarith) (by ring) hz using 1
    funext v; cases v <;> simp [Pi.single_apply]
  · rintro c ⟨c₀, hc₀, p, s, hs0, hs1, hc⟩
    obtain ⟨F, hF, hcF⟩ := (H5 c₀).1 hc₀
    rcases chW F hF c₀ hcF with ⟨g, hg, -, h⟩ | ⟨g, hg, -, h⟩
    · refine Or.inl ⟨(Sums.cht R g hg).comp (Sums.hom p s hs0.le hs1),
        ⟨Sums.cht R g hg, (F5 _).2 ⟨g, hg, Sums.cht_apply _ _ _⟩, p, s, hs0, hs1, fun x y hy => ?_⟩,
        fun x => ?_⟩
      · show Sums.cht R g hg (Sums.hom p s hs0.le hs1 x) = _
        rw [show Sums.hom p s hs0.le hs1 x = y from Subtype.ext hy.symm]
      · rw [hc x (Sums.hom p s hs0.le hs1 x) rfl]
        exact h _
    · refine Or.inr ⟨(Sums.cht R' g hg).comp (Sums.hom p s hs0.le hs1),
        ⟨Sums.cht R' g hg, (G5 _).2 ⟨g, hg, Sums.cht_apply _ _ _⟩, p, s, hs0, hs1,
          fun x y hy => ?_⟩,
        fun x => ?_⟩
      · show Sums.cht R' g hg (Sums.hom p s hs0.le hs1 x) = _
        rw [show Sums.hom p s hs0.le hs1 x = y from Subtype.ext hy.symm]
      · rw [hc x (Sums.hom p s hs0.le hs1 x) rfl]
        exact h _
  · intro c hc
    obtain ⟨g, hg, hcg⟩ := (F5 c).1 hc
    have hpos : (K.sum K').pos (Sum.inl ∘ g) := Or.inl ⟨g, hg, rfl⟩
    refine ⟨Sums.cht RW _ hpos, (H5 _).2 ⟨_, hpos, Sums.cht_apply _ _ _⟩, ?_⟩
    have : (⟨e.symm ∘ Sum.inl, e.symm.continuous.comp continuous_inl⟩ :
        C(Y.carrier, W.carrier)).comp c = Sums.cht RW _ hpos :=
      ContinuousMap.ext fun x => key₁ g x (c x) _ (hcg x) (Sums.cht_apply _ _ _ x)
    rw [this]
  · intro c hc
    obtain ⟨g, hg, hcg⟩ := (G5 c).1 hc
    have hpos : (K.sum K').pos (Sum.inr ∘ g) := Or.inr ⟨g, hg, rfl⟩
    refine ⟨Sums.cht RW _ hpos, (H5 _).2 ⟨_, hpos, Sums.cht_apply _ _ _⟩, ?_⟩
    have : (⟨e.symm ∘ Sum.inr, e.symm.continuous.comp continuous_inr⟩ :
        C(Y'.carrier, W.carrier)).comp c = Sums.cht RW _ hpos :=
      ContinuousMap.ext fun x => key₂ g x (c x) _ (hcg x) (Sums.cht_apply _ _ _ x)
    rw [this]

end StandardSurfaceConstruction

end
