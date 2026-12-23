import Canon.Lemmas.Bordism.Torus.StructuredSubset

/-!
# Cutting a structured simplex down to smaller intervals

A structured simplex of bordisms can be cut down to intervals each of which lies, at every
parameter, in one of its intervals, when the new family of boxes lies in the old one.  By moving
intervals inwards, a vertex is joined to its part over a family of intervals whose closed box
lies in the open box of the vertex.

## Main definitions

* `HigherBord.StrSimplex.cutTo`: the cut simplex.
* `HigherBord.Cuts.shrink`: intervals moved inwards.

## Main results

* `HigherBord.exists_piZero_mk_eq_cutTo`: a vertex is joined to its part over shrunk intervals.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

variable {r n d l : ℕ} {k k' : Fin d → ℕ}

/-- The part of a simplex of bordisms over smaller intervals, each inside one of its intervals. -/
def PBordSimplex.cutTo (σ : PBordSimplex r n d k l) (J : ∀ i : Fin d, IntSimplex (k' i) l)
    (hsub : boxFamily J ⊆ boxFamily σ.I)
    (hint : ∀ i j s, ∃ j', (σ.I i).a j' s ≤ (J i).a j s ∧ (J i).b j s ≤ (σ.I i).b j' s) :
    PBordSimplex r n d k' l where
  I := J
  M := σ.M ∩ Prod.snd ⁻¹' boxFamily J
  subset_box _ hx := hx.2
  isBounded := σ.isBounded.subset (Set.image_mono Set.inter_subset_left)
  isClosed x hx hbox := ⟨σ.isClosed x (closure_mono Set.inter_subset_left hx) (hsub hbox), hbox⟩
  proper K hK hKc := by
    have h : σ.M ∩ Prod.snd ⁻¹' boxFamily J ∩ Prod.snd ⁻¹' K = σ.M ∩ Prod.snd ⁻¹' K := by
      ext x
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hK h.2⟩, h.2⟩⟩
    rw [h]
    exact σ.proper K (hK.trans hsub) hKc
  submersion x hx := σ.simplicial_submersion J x hx.1 hx.2
  cut_submersive i j x hx h1 h2 := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r J
    obtain ⟨j', ha, hb⟩ := hint i j x.2.2
    rw [Total.image_inter_box σ.M J hW]
    exact (σ.cut_submersive i j' x hx.1 (ha.trans h1) (h2.trans hb)).inter_open hWo
      ((hW x).2 hx.2)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The part of a structured simplex over smaller intervals. -/
noncomputable def StrSimplex.cutTo (σ : StrSimplex F E r n d k l)
    (J : ∀ i : Fin d, IntSimplex (k' i) l) (hsub : boxFamily J ⊆ boxFamily σ.I)
    (hint : ∀ i j s, ∃ j', (σ.I i).a j' s ≤ (J i).a j s ∧ (J i).b j s ≤ (σ.I i).b j' s) :
    StrSimplex F E r n d k' l :=
  StrSimplex.ofContinuous (σ.toPBordSimplex.cutTo J hsub hint)
    (fun x => σ.base ⟨x.1, x.2.1⟩)
    (σ.continuous_base.comp (Continuous.subtype_mk continuous_subtype_val _))
    (fun x => (LinearEquiv.ofEq _ _ (verticalSpace_inter_box σ.M J x.2.2)).trans
      (σ.triv ⟨x.1, x.2.1⟩))
    (by
      let φ : verticalBundle (σ.toPBordSimplex.cutTo J hsub hint).M → verticalBundle σ.M :=
        fun p => ⟨p.1, p.2.1.1, (verticalSpace_inter_box σ.M J p.2.1.2) ▸ p.2.2⟩
      have hφ : Continuous φ := Continuous.subtype_mk continuous_subtype_val _
      exact σ.continuous_triv.comp hφ)

theorem StrSimplex.graphInf_cutTo (σ : StrSimplex F E r n d k l)
    (J : ∀ i : Fin d, IntSimplex (k' i) l) (hsub : boxFamily J ⊆ boxFamily σ.I)
    (hint : ∀ i j s, ∃ j', (σ.I i).a j' s ≤ (J i).a j s ∧ (J i).b j s ≤ (σ.I i).b j' s) :
    (σ.cutTo J hsub hint).graphInf = σ.graphInf ∩ {z | z.1.1.2 ∈ boxFamily J} := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨⟨q.1, q.2.1.1, (verticalSpace_inter_box σ.M J q.2.1.2) ▸ q.2.2⟩, rfl⟩, q.2.1.2⟩
  · rintro ⟨⟨q', rfl⟩, hbox⟩
    have hbox' : q'.1.1.2 ∈ boxFamily J := hbox
    exact ⟨⟨q'.1, ⟨q'.2.1, hbox'⟩, (verticalSpace_inter_box σ.M J hbox') ▸ q'.2.2⟩, rfl⟩

namespace Cuts

variable {a b : ℕ}

/-- The intervals moved inwards, so that the closed box they span lies in the open box. -/
noncomputable def shrink (I : Cuts a b) : Cuts a b := fun i =>
  { a := fun j _ => max ((I i).a j (ExtSimplex.vertex 0))
      ((2 * (I i).a 0 (ExtSimplex.vertex 0) + (I i).b 0 (ExtSimplex.vertex 0)) / 3)
    b := fun j _ => min ((I i).b j (ExtSimplex.vertex 0))
      (((I i).a (Fin.last _) (ExtSimplex.vertex 0) +
        2 * (I i).b (Fin.last _) (ExtSimplex.vertex 0)) / 3)
    smooth_a := fun _ => ExtSimplex.isSmooth_const _
    smooth_b := fun _ => ExtSimplex.isSmooth_const _
    lt := fun j _ => by
      have h0 := (I i).lt 0 (ExtSimplex.vertex 0)
      have hl := (I i).lt (Fin.last _) (ExtSimplex.vertex 0)
      have h1 := (I i).a_mono 0 j (Fin.zero_le _) (ExtSimplex.vertex 0)
      have h2 := (I i).a_mono j (Fin.last _) (Fin.le_last _) (ExtSimplex.vertex 0)
      have h3 := (I i).b_mono 0 j (Fin.zero_le _) (ExtSimplex.vertex 0)
      have h4 := (I i).b_mono j (Fin.last _) (Fin.le_last _) (ExtSimplex.vertex 0)
      have h5 := (I i).lt j (ExtSimplex.vertex 0)
      refine max_lt (lt_min h5 ?_) (lt_min ?_ ?_) <;> linarith
    a_mono := fun j j' h _ => max_le_max ((I i).a_mono j j' h _) le_rfl
    b_mono := fun j j' h _ => min_le_min ((I i).b_mono j j' h _) le_rfl }

end Cuts

/-- A vertex is joined to its part over shrunk intervals. -/
theorem exists_piZero_mk_eq_cutTo {a b : ℕ}
    (p : Cell (PBordStrGamma F E n (1 + 1)) 1 a b) :
    ∃ (r : ℕ) (σ : StrSimplex F E r n (1 + 1) (fun i => (index a b i).len) 0) (I : Cuts a b)
      (_ : σ.I = I) (p' : Cell (PBordStrGamma F E n (1 + 1)) 1 a b),
      SSet.π₀.mk p = SSet.π₀.mk p' ∧ p'.1.1 = I.shrink ∧
        p'.1.2 0 = σ.graphInf ∩ {z | z.1.1.2 ∈ boxFamily I.shrink} := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hσI, hσG⟩ := hr 0
  let I : Cuts a b := p.1.1
  let f₀ : Fin (1 + 1) → Fin (0 + 1) := fun _ => 0
  let τ := σ.spatial f₀
  let J : ∀ i, IntSimplex (index a b i).len 1 := fun i => IntSimplex.segment (I i) (I.shrink i)
  have hτI : ∀ (i : Fin (1 + 1)) j (s : ExtSimplex 1), (τ.I i).a j s = I.left i j ∧
      (τ.I i).b j s = I.right i j := fun i j s => by
    refine ⟨?_, ?_⟩
    · exact (congrFun (congrArg (fun J : ∀ i, IntSimplex (index a b i).len 0 => (J i).a j) hσI)
        _).trans (congrArg ((I i).a j) (Subsingleton.elim _ _))
    · exact (congrFun (congrArg (fun J : ∀ i, IntSimplex (index a b i).len 0 => (J i).b j) hσI)
        _).trans (congrArg ((I i).b j) (Subsingleton.elim _ _))
  have hint : ∀ i j s, ∃ j', (τ.I i).a j' s ≤ (J i).a j s ∧ (J i).b j s ≤ (τ.I i).b j' s := by
    intro i j s
    refine ⟨j, ?_, ?_⟩
    · rw [(hτI i j s).1]
      change I.left i j ≤ (1 - _) * I.left i j + _ * max _ _
      have h := le_max_left (I.left i j)
        ((2 * (I i).a 0 (ExtSimplex.vertex 0) + (I i).b 0 (ExtSimplex.vertex 0)) / 3)
      unfold Cuts.left at h ⊢
      nlinarith [Real.smoothTransition.nonneg (s.1 1), Real.smoothTransition.le_one (s.1 1)]
    · rw [(hτI i j s).2]
      change (1 - _) * I.right i j + _ * min _ _ ≤ I.right i j
      have h := min_le_left (I.right i j) (((I i).a (Fin.last _) (ExtSimplex.vertex 0) +
        2 * (I i).b (Fin.last _) (ExtSimplex.vertex 0)) / 3)
      unfold Cuts.right at h ⊢
      nlinarith [Real.smoothTransition.nonneg (s.1 1), Real.smoothTransition.le_one (s.1 1)]
  have hsub : boxFamily J ⊆ boxFamily τ.I := fun q hq i => by
    obtain ⟨j, hj, -⟩ := hint i 0 q.2
    obtain ⟨j', -, hj'⟩ := hint i (Fin.last _) q.2
    exact ⟨lt_of_le_of_lt (((τ.I i).a_mono 0 j (Fin.zero_le _) q.2).trans hj) (hq i).1,
      lt_of_lt_of_le (hq i).2 (hj'.trans ((τ.I i).b_mono j' _ (Fin.le_last _) q.2))⟩
  let e : (((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ)).obj (op (index a b))) _⦋1⦌ :=
    ⟨(J, fun _ => (τ.cutTo J hsub hint).graphInf), ⟨r, fun _ => ⟨τ.cutTo J hsub hint, rfl, rfl⟩⟩,
      fun i j h => absurd (Subsingleton.elim i j) h⟩
  refine ⟨r, σ, I, hσI, (((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ)).obj (op (index a b))).δ 0 e,
    SSet.π₀.sound (SSet.Edge.mk e ?_ rfl), ?_, ?_⟩
  all_goals
    have h₀ : ((SimplexCategory.δ (1 : Fin 2)).toOrderHom : Fin 1 → Fin 2) = fun _ => 0 := by
      funext j
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      rfl
    have h₁ : ((SimplexCategory.δ (0 : Fin 2)).toOrderHom : Fin 1 → Fin 2) = fun _ => 1 := by
      funext j
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      rfl
  · change StableStrTuple.spatial (SimplexCategory.δ (1 : Fin 2)).toOrderHom _ = _
    rw [h₀]
    have hb : (fun i => (J i).spatial (fun _ : Fin 1 => (0 : Fin 2))) = I :=
      funext fun i => IntSimplex.segment_spatial_zero _ _
    refine Subtype.ext (Prod.ext hb (funext fun β => ?_))
    obtain rfl : β = 0 := Fin.fin_one_eq_zero β
    rw [show p.1.2 0 = σ.graphInf from hσG.symm]
    change GraphInf.map (fun _ => 0) ⁻¹' (τ.cutTo J hsub hint).graphInf = σ.graphInf
    rw [StrSimplex.graphInf_cutTo, Set.preimage_inter, StrSimplex.graphInf_spatial,
      ← Set.preimage_comp]
    have hid : GraphInf.map (F := F) (E := E) (d := 1 + 1) f₀ ∘
        GraphInf.map (fun _ : Fin 1 => (0 : Fin 2)) =
        (id : GraphInf F E (1 + 1) 0 → _) := funext fun z => Prod.ext (Prod.ext (Prod.ext rfl
          (Prod.ext rfl (Subsingleton.elim _ _))) rfl) rfl
    rw [hid, Set.preimage_id, Set.inter_eq_left]
    rintro _ ⟨q, rfl⟩
    intro i
    have hq : ((q.1.1.2.1, q.1.1.2.2) : (Fin (1 + 1) → ℝ) × ExtSimplex 0) ∈ boxFamily I :=
      (show σ.I = I from hσI) ▸ σ.subset_box q.1.1 q.2.1
    have ha := congrFun (congrArg (fun K : ∀ i, IntSimplex (index a b i).len 0 => (K i).a 0) hb)
      q.1.1.2.2
    have hb' := congrFun (congrArg
      (fun K : ∀ i, IntSimplex (index a b i).len 0 => (K i).b (Fin.last _)) hb) q.1.1.2.2
    exact ⟨ha.symm ▸ (hq i).1, hb'.symm ▸ (hq i).2⟩
  · change (fun i => (J i).spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom) = _
    rw [h₁]
    exact funext fun i => IntSimplex.segment_spatial_one _ _
  · change GraphInf.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom ⁻¹'
      (τ.cutTo J hsub hint).graphInf = _
    rw [h₁, StrSimplex.graphInf_cutTo, Set.preimage_inter, StrSimplex.graphInf_spatial,
      ← Set.preimage_comp]
    have hid : GraphInf.map (F := F) (E := E) (d := 1 + 1) f₀ ∘
        GraphInf.map (fun _ : Fin 1 => (1 : Fin 2)) =
        (id : GraphInf F E (1 + 1) 0 → _) := funext fun z => Prod.ext (Prod.ext (Prod.ext rfl
          (Prod.ext rfl (Subsingleton.elim _ _))) rfl) rfl
    rw [hid, Set.preimage_id]
    congr 1
    ext z
    have hb : (fun i => (J i).spatial (fun _ : Fin 1 => (1 : Fin 2))) = I.shrink :=
      funext fun i => IntSimplex.segment_spatial_one _ _
    rw [← hb]
    rfl

end HigherBord
