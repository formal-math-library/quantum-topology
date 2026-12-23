/-
The values of the two sides of a bistellar move.
-/
import Canon.DefectTQFT.Proofs.PL.Chains.SignOrientation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementCells
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.MoveWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.PlacementRelation

/-!
# Values along a bistellar move

When the pattern of a move has weighted balls, the exponents of a weighting on the first side
extend to a weighting of the second for which both systems contain copies of one ball with equal
drawings.  So the two sides have the same values, provided that weightings do not change maps.

## Main results

* `FieldTheoryResults.Orbifold.exists_mem_stateSet_move`: a value on both sides.
* `FieldTheoryResults.Orbifold.stateSet_move`: a move of two or three tetrahedra keeps the values.
-/

open Function Set
open CategoryTheory MonoidalCategory DefectTQFT TensorCat DGGPR
open DefectTQFT.Away (Agree)
open Canon.Stellar (push)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

/-- The two ranges of a decomposition of a numbered type are complements. -/
theorem range_equiv_comp_compl {α β γ δ : Type*} {s : α → γ} {f : β → γ}
    (h : Bijective (Sum.elim s f)) (e : γ ≃ δ) : range (e ∘ f) = (range (e ∘ s))ᶜ := by
  ext d
  obtain ⟨x, hx⟩ := h.2 (e.symm d)
  rcases x with a | b
  · refine iff_of_false (fun ⟨b, hb⟩ => ?_) fun h' => h' ⟨a, by simp_all⟩
    exact Sum.inl_ne_inr (h.1 (hx.trans (by simp [← hb])) : Sum.inl a = Sum.inr b)
  · refine iff_of_true ⟨b, by simp_all⟩ fun ⟨a, ha⟩ => ?_
    exact Sum.inl_ne_inr (h.1 ((by simp [← ha] : Sum.elim s f (Sum.inl a) = e.symm d).trans hx.symm))

/-- Simplices that contain a face and simplices that do not decompose all simplices. -/
theorem bijective_star_far {W : Type} [TopologicalSpace W] {u : NamedTriangulation W ℕ}
    {A : Finset ℕ} {ι κ : Type*} {s : ι → u.T.Simplex 3} {f : κ → u.T.Simplex 3}
    (hs : Function.Injective s) (hf : Function.Injective f) (hA : ∀ t, A ⊆ (s t).1.image u.name)
    (hfA : ∀ x, ¬A ⊆ (f x).1.image u.name)
    (hstar : ∀ r : u.T.Simplex 3, A ⊆ r.1.image u.name → ∃ t, s t = r)
    (hfar : ∀ r : u.T.Simplex 3, ¬A ⊆ r.1.image u.name → ∃ x, f x = r) :
    Bijective (Sum.elim s f) := by
  refine ⟨hs.sumElim hf fun t x e => hfA x (e ▸ hA t), fun r => ?_⟩
  by_cases h : A ⊆ r.1.image u.name
  · exact (hstar r h).elim fun t ht => ⟨Sum.inl t, ht⟩
  · exact (hfar r h).elim fun x hx => ⟨Sum.inr x, hx⟩

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} (hθ : TensorCat.IsModular k θ)
  (hr : r ^ 2 = TensorCat.premodularDim k θ)
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {p q : NamedTriangulation V.carrier ℕ} {A₀ Q : Finset ℕ} {ε : p.T.Simplex 3 → ℤˣ}
  {ε' : q.T.Simplex 3 → ℤˣ} {v : Fin 5 ↪ ℕ} {P : Finset (Fin 5)} {σ : Bool}

include hr in
/-- **A value on both sides of a move**, from a weighting of the first side and smooth ends of
either side. -/
theorem exists_mem_stateSet_move (hex : p.IsExchangeOf q A₀ Q)
    (hadm : Pachner.IsAdmissible (some 4) p.faces A₀ Q)
    (hbd : ∀ z, (∀ a ∈ A₀, p.coord z a ≠ 0) →
      p.T.toHomeomorph z ∉ (𝓡∂ (2 + 1)).boundary V.carrier)
    (hε : Manifold.IsFundamentalCycle V.orientation (p.T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle V.orientation (q.T.signedChain ε'))
    (hag : Agree A₀ Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')))
    (hv : A₀ ∪ Q = Finset.univ.map v) (hP : P.map v = Q)
    (hA2 : 1 < A₀.card) (hQ2 : 1 < Q.card)
    (hop : ∀ i j a b, p.name i = v a → p.name j = v b → a < b → i < j)
    (hoq : ∀ i j a b, q.name i = v a → q.name j = v b → a < b → i < j)
    (hposp : ∀ (s : p.T.Simplex 3) l, l ∈ P → p.name ∘ s.vertex = v ∘ l.succAbove →
      (ε s == -1) = cellPositive σ P l)
    (hposq : ∀ (s : q.T.Simplex 3) l, l ∉ P → q.name ∘ s.vertex = v ∘ l.succAbove →
      (ε' s == -1) = cellPositive σ P l)
    (hball : HasWeightedBall D hθ.1.2 σ P) (n : ℤ)
    {h : Fin p.T.numVertices → Fin p.T.numVertices → PUnit.{1}}
    {h' : Fin q.T.numVertices → Fin q.T.numVertices → PUnit.{1}}
    {w : p.T.Simplex 3 → Fin 4 → Fin 4 → ℕ} (hw : IsWeighting p.T w)
    (hd : HasSmoothEnds (weightedData D p.T ε hε.2.1 w) ∨
      ∃ w₀, HasSmoothEnds (weightedData D q.T ε' hε'.2.1 w₀)) :
    ∃ f, f ∈ stateSet D Z V n p.T ε h ∧ f ∈ stateSet D Z V n q.T ε' h' := by
  classical
  -- the ball of the exponents on the first side
  let m₀ : Fin 5 → Fin 4 → Fin 4 → ℕ := fun l =>
    if hl : ∃ s : p.T.Simplex 3, p.name ∘ s.vertex = v ∘ l.succAbove then w hl.choose else 0
  obtain ⟨m, hmeq, hm, l₀, B, miss, hB, hmiss, hmiss', hpos, hdata, hrel⟩ := hball m₀
  have hQ : ∀ i, i ∈ range (miss false) ↔ v i ∈ Q := fun i => by
    rw [hmiss, ← hP, Finset.mem_map']
    exact Iff.rfl
  have hA : ∀ i, i ∈ range (miss true) ↔ v i ∈ A₀ := fun i => by
    rw [hmiss', Set.mem_compl_iff, Finset.mem_coe]
    have hi : v i ∈ A₀ ∪ Q := hv ▸ Finset.mem_map_of_mem v (Finset.mem_univ i)
    constructor
    · exact fun hn => (Finset.mem_union.1 hi).resolve_right fun hq =>
        hn ((Finset.mem_map' v).1 (hP.symm ▸ hq))
    · exact fun ha hin => Finset.disjoint_left.1 hex.exchange.disjoint ha
        (hP ▸ Finset.mem_map_of_mem v hin)
  have hmem₀ : ∀ t, miss false t ∈ P := fun t => by
    rw [← Finset.mem_coe, ← hmiss]
    exact ⟨t, rfl⟩
  have hmem₁ : ∀ t, miss true t ∉ P := fun t hmem =>
    (show miss true t ∈ (P : Set (Fin 5))ᶜ from hmiss' ▸ ⟨t, rfl⟩) hmem
  have hsurj : ∀ (T : TriangulationB V.carrier) (δ : T.Simplex 3 → ℤˣ),
      Manifold.IsFundamentalCycle V.orientation (T.signedChain δ) → ∀ x,
        ∃ (s : T.Simplex 3) (y : stdSimplex ℝ (Fin 4)), s.toSingular y = x := fun T δ hδ x => by
    obtain ⟨t, y, hy⟩ := (TetraSystem.ofTriangulation T δ hδ.2.1).cell_surjective x
    exact ⟨_, y, hy⟩
  obtain ⟨E, sp, sq, e, H, hE, hEB, hspn, hsqn, hcp, hcq, hfar, hfix⟩ :=
    hex.exists_move_homeomorph hB false true hadm hbd hv hQ hA hop hoq (hsurj _ _ hε)
      (hsurj _ _ hε')
  have hfix' : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, e x = x := fun x hx => (hfix x hx).1
  have heB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier :=
    (image_congr hfix').trans (image_id' _)
  have hin : ∀ y, e (V.inEnd y) = V.inEnd y := fun y =>
    hfix' _ (BordismB.inEnd_mem_boundary V y)
  have hout' : ∀ y, e (V.outEnd y) = V.outEnd y := fun y =>
    hfix' _ (BordismB.outEnd_mem_boundary V y)
  set T₁ := TriangulationB.ofHomeomorph q.T.complex (q.T.toHomeomorph.trans e)
  have hor₁ : ((TetraSystem.ofTriangulation q.T ε' hε'.2.1).map e heB).IsOriented V.orientation :=
    (SurgeryHQFT.isOriented_ofTriangulation hε').map_of_homotopy e heB H fun t x hx =>
      ((hfix x hx).2 t).symm ▸ hx
  have hε₁ : AlgebraicTopology.singularChainBoundary V.carrier 3 (T₁.signedChain ε') ∈
      AlgebraicTopology.singularChainsIn V.carrier ((𝓡∂ 3).boundary V.carrier) 2 := by
    have e₁ := (Manifold.isFundamentalCycle_iff.1 hor₁).2.1
    rwa [show ((TetraSystem.ofTriangulation q.T ε' hε'.2.1).map e heB).chain =
      T₁.signedChain ε' from ?_] at e₁
    refine (Fintype.equivFin (T₁.Simplex 3)).symm.sum_comp (fun s => Finsupp.single s.toSSet
      (if (ε' s == -1) = true then (-1 : ℤ) else 1)) |>.trans ?_
    refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
    rcases Int.units_eq_one_or (ε' s) with h | h <;> simp [h]
  -- the simplices away from the move
  let num := (Fintype.equivFin {s : p.T.Simplex 3 // ¬A₀ ⊆ s.1.image p.name}).symm
  let fp := fun x => (num x).1
  have hright := fun x => hex.exists_simplex_right (fp x) (num x).2
  choose fq hfqn hfqQ using hright
  have hstarmem : ∀ {u : NamedTriangulation V.carrier ℕ} {s : u.T.Simplex 3} {l : Fin 5}
      {R : Finset ℕ}, u.name ∘ s.vertex = v ∘ l.succAbove → R ⊆ Finset.univ.map v → v l ∉ R →
      R ⊆ s.1.image u.name := fun {u s l R} hs hR hl a ha => by
    rw [← u.image_name_vertex, hs]
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hR ha)
    rcases Fin.eq_self_or_eq_succAbove l i with rfl | ⟨j, rfl⟩
    · exact absurd ha hl
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hAsp : ∀ t, A₀ ⊆ (sp t).1.image p.name := fun t =>
    hstarmem (hspn t) (hv ▸ Finset.subset_union_left) fun ha =>
      Finset.disjoint_left.1 hex.exchange.disjoint ha ((hQ _).1 ⟨t, rfl⟩)
  have hQsq : ∀ t, Q ⊆ (sq t).1.image q.name := fun t =>
    hstarmem (hsqn t) (hv ▸ Finset.subset_union_right) fun hq =>
      Finset.disjoint_left.1 hex.exchange.disjoint ((hA _).1 ⟨t, rfl⟩) hq
  have hexq : Pachner.IsAdmissible (some 4) q.faces Q A₀ := fun d hd =>
    ⟨by rw [Nat.add_comm, (hadm d hd).1], fun w h1 h2 hm => (hadm d hd).2 w h2 h1
      ((hex.exchange.union_mem_exchange_iff_of_disjoint p.isFiniteComplex_faces h2 h1).1
        (hex.faces_eq ▸ hm))⟩
  have hinj : ∀ {u : NamedTriangulation V.carrier ℕ} {c : ℕ} (f : Fin c ↪ Fin 5)
      (g : Fin c → u.T.Simplex 3), (∀ t, u.name ∘ (g t).vertex = v ∘ (f t).succAbove) →
      Function.Injective g := fun {u c} f g hg t t' ht => by
    refine f.injective (Fin.succAbove_left_injective (funext fun j => v.injective ?_))
    have := congrFun (hg t) j
    rw [ht] at this
    exact this.symm.trans (congrFun (hg t') j)
  have hfqi : Function.Injective fq := fun x x' hx => by
    refine num.injective (Subtype.ext (p.eq_of_name_comp_eq ?_))
    show p.name ∘ (fp x).vertex = p.name ∘ (fp x').vertex
    rw [← hfqn x, ← hfqn x', hx]
  have hbp : Bijective (Sum.elim sp fp) :=
    bijective_star_far (hinj _ sp hspn) (Subtype.val_injective.comp num.injective) hAsp
      (fun x => (num x).2) (fun s hs => p.exists_eq_star hadm hv hQ hspn hs)
      fun s hs => ⟨num.symm ⟨s, hs⟩, congrArg Subtype.val (num.apply_symm_apply _)⟩
  have hbq : Bijective (Sum.elim sq fq) := by
    refine bijective_star_far (hinj _ sq hsqn) hfqi hQsq hfqQ
      (fun s hs => q.exists_eq_star hexq (by rw [Finset.union_comm, hv]) hA hsqn hs) fun s hs => ?_
    obtain ⟨s₀, hs₀, hA₀⟩ := hex.exists_simplex_left s hs
    refine ⟨num.symm ⟨s₀, hA₀⟩, q.eq_of_name_comp_eq ((hfqn _).trans ?_)⟩
    simp only [fp, Equiv.apply_symm_apply, hs₀]
  -- the exponents on the second side
  let w' : q.T.Simplex 3 → Fin 4 → Fin 4 → ℕ := fun s =>
    Sum.elim (fun t => m (miss true t)) (fun x => w (fp x)) ((Equiv.ofBijective _ hbq).symm s)
  have hwp : ∀ t, w (sp t) = m (miss false t) := fun t => by
    have hl : ∃ s : p.T.Simplex 3, p.name ∘ s.vertex = v ∘ (miss false t).succAbove :=
      ⟨sp t, hspn t⟩
    rw [hmeq _ (hmem₀ t)]
    simp only [m₀, dif_pos hl]
    exact congrArg w (p.eq_of_name_comp_eq ((hspn t).trans hl.choose_spec.symm))
  have hwq : ∀ t, w' (sq t) = m (miss true t) := fun t => by
    simp only [w']
    rw [show sq t = (Equiv.ofBijective _ hbq) (Sum.inl t) from rfl, Equiv.symm_apply_apply]
    rfl
  have hwfar : ∀ x, w' (fq x) = w (fp x) := fun x => by
    simp only [w']
    rw [show fq x = (Equiv.ofBijective _ hbq) (Sum.inr x) from rfl, Equiv.symm_apply_apply]
    rfl
  have hw' : IsWeighting q.T w' := isWeighting_exchange hex hadm hbd hv hP hm hmiss hmiss' hspn
    hsqn hfqQ hfqn hbp hbq hw hwp hwq hwfar
  have hsign : ∀ x, ε' (fq x) = ε (fp x) := fun x => by
    have h₁ := hag (p.name ∘ (fp x).vertex ∘ (1 : Equiv.Perm (Fin 4)))
      (by simpa only [Equiv.Perm.coe_one, comp_id, p.image_name_vertex] using (num x).2)
      (by simpa only [Equiv.Perm.coe_one, comp_id, ← hfqn, q.image_name_vertex] using hfqQ x)
    rw [push_signedTuples_vertex_comp] at h₁
    rw [show p.name ∘ (fp x).vertex ∘ (1 : Equiv.Perm (Fin 4)) =
      q.name ∘ (fq x).vertex ∘ (1 : Equiv.Perm (Fin 4)) by simp [← hfqn],
      push_signedTuples_vertex_comp] at h₁
    exact Units.ext (by simpa using h₁)
  let sys : Bool → TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) := fun i =>
    bif i then TetraSystem.ofTriangulation T₁ ε' hε₁
    else TetraSystem.ofTriangulation p.T ε hε.2.1
  let inner : ∀ i, Fin (B.system i).card ↪ Fin (sys i).card := fun i => match i with
    | false => ⟨fun t => Fintype.equivFin (p.T.Simplex 3) (sp t),
        (Equiv.injective _).comp fun t t' ht =>
          Sum.inl.inj (hbp.1 (ht : Sum.elim sp fp (Sum.inl t) = Sum.elim sp fp (Sum.inl t')))⟩
    | true => ⟨fun t => Fintype.equivFin (T₁.Simplex 3) (sq t),
        (Equiv.injective _).comp fun t t' ht =>
          Sum.inl.inj (hbq.1 (ht : Sum.elim sq fq (Sum.inl t) = Sum.elim sq fq (Sum.inl t')))⟩
  let outside : ∀ i, Fin (Fintype.card {s : p.T.Simplex 3 // ¬A₀ ⊆ s.1.image p.name}) ↪
      Fin (sys i).card := fun i => match i with
    | false => ⟨fun x => Fintype.equivFin (p.T.Simplex 3) (fp x),
        (Equiv.injective _).comp fun x x' hx =>
          Sum.inr.inj (hbp.1 (hx : Sum.elim sp fp (Sum.inr x) = Sum.elim sp fp (Sum.inr x')))⟩
    | true => ⟨fun x => Fintype.equivFin (T₁.Simplex 3) (fq x),
        (Equiv.injective _).comp fun x x' hx =>
          Sum.inr.inj (hbq.1 (hx : Sum.elim sq fq (Sum.inr x) = Sum.elim sq fq (Sum.inr x')))⟩
  let data : ∀ i, (sys i).DualData C := fun i => match i with
    | false => weightedData D p.T ε hε.2.1 w
    | true => weightedData D T₁ ε' hε₁ w'
  have hposM : ∀ i t, (B.system i).positive t = cellPositive σ P (miss i t) := fun i t => by
    rw [hpos, cellPositive]
    cases i
    · simp [hmem₀ t]
    · simp [hmem₁ t]
  have hpositive : ∀ i t, (sys i).positive (inner i t) = (B.system i).positive t := by
    rintro (_ | _) t
    · show (ε ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (sp t))) == -1) = _
      rw [Equiv.symm_apply_apply, hposM]
      exact hposp _ _ (hmem₀ t) (hspn t)
    · show (ε' ((Fintype.equivFin (T₁.Simplex 3)).symm (Fintype.equivFin _ (sq t))) == -1) = _
      rw [Equiv.symm_apply_apply, hposM]
      exact hposq _ _ (hmem₁ t) (hsqn t)
  have hposout : ∀ x, (sys true).positive (outside true x) = (sys false).positive
      (outside false x) := fun x => by
    show (ε' ((Fintype.equivFin (T₁.Simplex 3)).symm (Fintype.equivFin _ (fq x))) == -1) =
      (ε ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (fp x))) == -1)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hsign]
  have hcouponout : ∀ x, (data true).coupon (outside true x) =
      (data false).coupon (outside false x) := fun x => by
    show datumCoupon D ((sys true).positive (outside true x))
        (w' ((Fintype.equivFin (T₁.Simplex 3)).symm (Fintype.equivFin _ (fq x)))) =
      datumCoupon D ((sys false).positive (outside false x))
        (w ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (fp x))))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hposout, hwfar]
  have hcellout : ∀ x, (sys true).cell (outside true x) = (sys false).cell (outside false x) :=
    fun x => by
      ext y
      show e (TriangulationB.Simplex.toSingular (T := q.T)
        ((Fintype.equivFin (T₁.Simplex 3)).symm (Fintype.equivFin _ (fq x))) y) =
          ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (fp x))).toSingular y
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hfar _ (hfqQ x),
        q.toSingular_eq_of_names hex.coincide.symm (hfqn x)]
  let Pl : B.Placement V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)
      (Fintype.card {s : p.T.Simplex 3 // ¬A₀ ⊆ s.1.image p.name}) :=
    ModelBall.Placement.ofCells B sys E inner outside
      (by
        rintro (_ | _)
        exacts [range_equiv_comp_compl hbp (Fintype.equivFin _),
          range_equiv_comp_compl hbq (Fintype.equivFin (T₁.Simplex 3))])
      (by
        rintro (_ | _) t y
        · show ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (sp t))).toSingular y = _
          rw [Equiv.symm_apply_apply]
          exact hcp t y
        · show e (TriangulationB.Simplex.toSingular (T := q.T)
            ((Fintype.equivFin (T₁.Simplex 3)).symm (Fintype.equivFin _ (sq t))) y) = _
          rw [Equiv.symm_apply_apply]
          exact hcq t y)
      (by rintro (_ | _) (_ | _) x <;> first | rfl | exact hcellout x | exact (hcellout x).symm)
      false hE.injOn hEB hpositive
      (by rintro (_ | _) (_ | _) x <;> first | rfl | exact hposout x | exact (hposout x).symm)
      data
      (by rintro (_ | _) t j <;> rw [hdata] <;> rfl)
      (by
        rintro (_ | _) t <;> rw [hdata] <;> refine congrArg Arrow.mk ?_
        · show datumCoupon D ((sys false).positive (inner false t))
            (w ((Fintype.equivFin (p.T.Simplex 3)).symm (Fintype.equivFin _ (sp t)))) = _
          rw [Equiv.symm_apply_apply, hpositive, hposM, hwp]
          rfl
        · show datumCoupon D ((sys true).positive (inner true t))
            (w' ((Fintype.equivFin (T₁.Simplex 3)).symm (Fintype.equivFin _ (sq t)))) = _
          rw [Equiv.symm_apply_apply, hpositive, hposM, hwq]
          rfl)
      (by rintro (_ | _) (_ | _) x j <;> rfl)
      (by
        rintro (_ | _) (_ | _) x <;> first
          | rfl
          | exact congrArg Arrow.mk (hcouponout x)
          | exact congrArg Arrow.mk (hcouponout x).symm)
  have hor : ∀ i, (Pl.system i).IsOriented V.orientation := by
    rintro (_ | _)
    · exact SurgeryHQFT.isOriented_ofTriangulation hε
    · exact (congrArg (Manifold.IsFundamentalCycle V.orientation)
        (SurgeryHQFT.chain_ofTriangulation (T := T₁) hε₁)).mpr
          ((congrArg (Manifold.IsFundamentalCycle V.orientation)
            (SurgeryHQFT.chain_ofTriangulation (T := T₁) hε₁)).mp hor₁)
  have hsum : ∑ i : Bool, (bif i then (1 : k) else -1) •
      (B.drawing i).presentedVal hθ.1.2 B.isCentred_bottom B.isCentred_top = 0 := by
    rw [one_smul, one_smul] at hrel
    simp [hrel]
  have hdp : HasSmoothEnds (Pl.data false) := by
    rcases hd with hd | ⟨w₀, hd⟩
    · exact hd
    · refine HasSmoothEnds.of_placement Pl (i := true) ?_ false
      exact HasSmoothEnds.constData_congr
        ((hasSmoothEnds_map_iff (weightedData D q.T ε' hε'.2.1 w₀) e heB hfix').2 hd)
  obtain ⟨F, hF, hFs⟩ := exists_isGraphMap_relation Z hθ hr _ hsum Pl hor hdp n
  have hFeq : F true = F false := by
    simp only [Fintype.sum_bool, cond_true, cond_false, one_smul, neg_smul] at hFs
    exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans hFs)
  refine ⟨vertexFactor D p.T • F false, ⟨hε, w, hw, hdp, F false, hF false, rfl⟩,
    ⟨hε', w', hw', (hasSmoothEnds_map_iff (weightedData D q.T ε' hε'.2.1 w') e heB hfix').1
      (HasSmoothEnds.of_placement Pl hdp true), F true,
      (TetraSystem.DualData.isGraphMap_map_iff (d := weightedData D q.T ε' hε'.2.1 w') e heB
        hin hout' (F true)).1 (hF true), ?_⟩⟩
  rw [hFeq, vertexFactor_exchange hex hA2 hQ2]

include hr in
/-- **A move of two or three tetrahedra with weighted balls keeps the values.** -/
theorem stateSet_move (hfree : IsWeightFree D Z) (hex : p.IsExchangeOf q A₀ Q)
    (hadm : Pachner.IsAdmissible (some 4) p.faces A₀ Q)
    (hbd : ∀ z, (∀ a ∈ A₀, p.coord z a ≠ 0) →
      p.T.toHomeomorph z ∉ (𝓡∂ (2 + 1)).boundary V.carrier)
    (hε : Manifold.IsFundamentalCycle V.orientation (p.T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle V.orientation (q.T.signedChain ε'))
    (hag : Agree A₀ Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')))
    (hv : A₀ ∪ Q = Finset.univ.map v) (hP : P.map v = Q)
    (hA2 : 1 < A₀.card) (hQ2 : 1 < Q.card)
    (hop : ∀ i j a b, p.name i = v a → p.name j = v b → a < b → i < j)
    (hoq : ∀ i j a b, q.name i = v a → q.name j = v b → a < b → i < j)
    (hposp : ∀ (s : p.T.Simplex 3) l, l ∈ P → p.name ∘ s.vertex = v ∘ l.succAbove →
      (ε s == -1) = cellPositive σ P l)
    (hposq : ∀ (s : q.T.Simplex 3) l, l ∉ P → q.name ∘ s.vertex = v ∘ l.succAbove →
      (ε' s == -1) = cellPositive σ P l)
    (hball : HasWeightedBall D hθ.1.2 σ P) (n : ℤ)
    (h : Fin p.T.numVertices → Fin p.T.numVertices → PUnit.{1})
    (h' : Fin q.T.numVertices → Fin q.T.numVertices → PUnit.{1}) :
    stateSet D Z V n q.T ε' h' = stateSet D Z V n p.T ε h := by
  have key := fun w hw hd => exists_mem_stateSet_move (Z := Z) hθ hr hex hadm hbd hε hε' hag hv
    hP hA2 hQ2 hop hoq hposp hposq hball n (h := h) (h' := h') (w := w) hw hd
  ext f
  constructor <;> intro hf <;> obtain ⟨_, w₀, hw₀, hd, -⟩ := id hf
  · obtain ⟨w, hw⟩ := exists_isWeighting hε.2.1
    obtain ⟨g, hgp, hgq⟩ := key w hw (Or.inr ⟨w₀, hd⟩)
    rwa [stateSet_subsingleton hfree hf hgq]
  · obtain ⟨g, hgp, hgq⟩ := key w₀ hw₀ (Or.inl hd)
    rwa [stateSet_subsingleton hfree hf hgp]

end FieldTheoryResults.Orbifold

end
