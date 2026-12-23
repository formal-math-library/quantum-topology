/-
Detection of coCartesian edges of the power along single cubes at one cube.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.CubeCurrying
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.CoCartesianAlongRho

/-!
# The power along single cubes is detected at one cube

A family of single cubes projects to each of its cubes by coCartesian edges, and the diagrams of
the power send these to coCartesian edges; so an edge of the power is coCartesian as soon as it
is coCartesian at each family of one cube (Lurie, *Higher algebra*, Remark 2.1.2.19).

## Main results

* `FieldTheoryResults.DefectTriple.exists_singleCubes_rho`
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_cubePowers_of_one`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The smash product of two projections to points is the projection to their pair. -/
theorem smash_map_rho_rho {t m : ℕ} (i : Fin t) (j : Fin m) :
    FinPtd.smash.map ((FinPtd.rho.{u} t i, FinPtd.rho.{u} m j) :
        (FinPtd.of.{u} t, FinPtd.of.{u} m) ⟶ (FinPtd.of.{u} 1, FinPtd.of.{u} 1)) =
      FinPtd.rho.{u} (t * m) (finProdFinEquiv (i, j)) := by
  funext (x : Fin (t * m))
  change (FinPtd.rho.{u} t i (finProdFinEquiv.symm x).1).bind (fun a : Fin 1 =>
      (FinPtd.rho.{u} m j (finProdFinEquiv.symm x).2).map fun b : Fin 1 =>
        finProdFinEquiv (a, b)) = _
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [Equiv.symm_apply_apply]
  unfold FinPtd.rho
  by_cases ha : a = i
  · subst ha
    by_cases hb : b = j
    · subst hb
      simp only [if_pos, Option.map_some, Option.bind_some]
      exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
    · rw [if_pos rfl, Option.bind_some, if_neg hb, Option.map_none, if_neg]
      exact fun h => hb (congrArg Prod.snd (finProdFinEquiv.injective h))
  · rw [if_neg ha, Option.bind_none, if_neg]
    exact fun h => ha (congrArg Prod.fst (finProdFinEquiv.injective h))

/-- A family of single cubes projects to each of its cubes within the families of single
cubes. -/
theorem exists_singleCubes_rho {d m : ℕ} (o : (singleCubes.{u} d : SSet.{u}) _⦋0⦌)
    (ho : (cubeFamilies.proj.{u} d).app _ o.1 = NFin.pt m) (j : Fin m) :
    ∃ r : (singleCubes.{u} d : SSet.{u}) _⦋1⦌, (singleCubes.{u} d : SSet.{u}).δ 1 r = o ∧
      IsCoCartesianEdge (cubeFamilies.proj.{u} d) r.1 ∧
      (cubeFamilies.proj.{u} d).app _ r.1 = (NFin.rho m j).edge := by
  obtain ⟨⟨v, hv⟩, hs⟩ := o
  have hs' : ∀ i, (FrOp.family v).piece i = Sum.inl 1 := (vertex_mem_fullSubcomplex_iff _).1 hs
  obtain ⟨⟨⟨c⟩, P⟩, rfl⟩ : ∃ X : FrFam.{u} d, v = FrOp.vertex X :=
    ⟨_, (FrOp.vertex_family v).symm⟩
  obtain rfl : P = fun _ => Sum.inl 1 := funext hs'
  obtain rfl : c = m := by
    have h := (FrOp.proj_vertex _).symm.trans ho
    exact congrArg (fun z => (nerveEquiv z).card) h
  obtain ⟨N, g, hg, hN, hi, hc⟩ := exists_isCoCartesianEdge_cubeFamilies.{u} (n := d)
    (fun _ : Fin c => 1) (FinPtd.rho.{u} c j : Fin c → Option (Fin 1))
  refine ⟨⟨⟨_, hg⟩, ?_⟩, Subtype.ext (Subtype.ext (FrOp.δ_one_ofNerve_app_mk₁ g)), hc,
    (FrOp.proj_app_edge g).trans (congrArg (fun φ : FinPtd.of.{u} c ⟶ FinPtd.of 1 =>
      ComposableArrows.mk₁ φ) hi)⟩
  have key : ∀ (v : (FrOp.{u} d) _⦋0⦌) (X : FrFam.{u} d), v = FrOp.vertex X →
      (∀ i, X.piece i = Sum.inl 1) → ∀ i, (FrOp.family v).piece i = Sum.inl 1 := by
    rintro _ X rfl h
    exact h
  refine edge_mem_fullSubcomplex_of_mem (Edge.mk' _) ?_ ?_
  · exact key _ _ (FrOp.δ_one_ofNerve_app_mk₁ g) fun _ => rfl
  · refine key _ _ (FrOp.δ_zero_ofNerve_app_mk₁ g) fun i => congrArg Sum.inl ((hN i).trans ?_)
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_eq_one]
    refine ⟨j, Finset.ext fun t => ?_⟩
    refine ⟨fun h => Finset.mem_singleton.2 ?_, fun h => ?_⟩
    · have h' := (Finset.mem_filter.1 h).2
      by_contra hne
      rw [show FinPtd.rho.{u} c j t = none from if_neg hne] at h'
      exact absurd h' (by simp)
    · obtain rfl := Finset.mem_singleton.1 h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (if_pos rfl).trans
        (congrArg some (Subsingleton.elim (α := Fin 1) _ _))⟩

/-- **An edge of the power along single cubes is coCartesian if it is so at each single cube.** -/
theorem isCoCartesianEdge_cubePowers_of_one (d : ℕ) {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q)
    (f : (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d) : SSet.{u}) _⦋1⦌)
    (h : ∀ o : (singleCubes.{u} d : SSet.{u}) _⦋0⦌,
      (cubeFamilies.proj.{u} d).app _ o.1 = NFin.pt 1 → IsCoCartesianEdge q
        ((powers.eval q _).app _ ((singleCubes.{u} d : SSet.{u}).σ 0 o, f.1))) :
    IsCoCartesianEdge (partPowers.proj (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)) f := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have hU := (isSymmetricMonoidal_cubePowers d hq).isCoCartesianFibration
  refine (isCoCartesianEdge_markedPowers_iff hc f).2 fun o => ?_
  let p := cubeFamilies.proj.{u} d
  let O : SSet.{u} := singleCubes.{u} d
  let U : SSet.{u} := partPowers p q (singleCubes.{u} d)
  let P := powers q (smashPairing ((singleCubes.{u} d).ι ≫ p))
  let ev := powers.eval q (smashPairing ((singleCubes.{u} d).ι ≫ p))
  have := quasicategory_cubeFamilies.{u} d
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have := hU.1
  have : Quasicategory U := quasicategory_of_innerFibration (partPowers.proj p q _)
  let E : O ⊗ U ⟶ V := O ◁ (partPowers p q _).ι ≫ ev
  let qU := partPowers.proj p q (singleCubes.{u} d)
  have hE : ∀ {l : ℕ} (z : (O ⊗ U) _⦋l⦌), q.app _ (E.app _ z) =
      smashNFin.app _ (qU.app _ z.2, p.app _ z.1.1) := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (powers.eval_comp q (smashPairing ((singleCubes.{u} d).ι ≫ p))) _)
      ((z.1, z.2.1) : (O ⊗ P : SSet.{u}) _⦋_⦌)
  obtain ⟨m, hm⟩ : ∃ m, p.app _ o.1 = NFin.pt m :=
    ⟨(nerveEquiv (p.app _ o.1)).card, ComposableArrows.ext₀ rfl⟩
  let x' : U _⦋0⦌ := U.δ 0 f
  obtain ⟨t, ht⟩ : ∃ t, qU.app _ x' = NFin.pt t :=
    ⟨(nerveEquiv (qU.app _ x')).card, ComposableArrows.ext₀ rfl⟩
  let e₀ : Edge (X := (O ⊗ U : SSet.{u})) (o, U.δ 1 f) (o, x') :=
    Edge.mk (O.σ 0 o, f) (Prod.ext (δ_comp_σ_succ_apply (i := 0) o) rfl)
      (Prod.ext (δ_comp_σ_self_apply (i := 0) o) rfl)
  change IsCoCartesianEdge q (e₀.map E).edge
  refine hq.isCoCartesianEdge_of_rho (e₀.map E) (n := t * m) ?_ fun γ => ?_
  · refine (hE (o, x')).trans ?_
    rw [ht, hm]
    exact ComposableArrows.ext₀ rfl
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective γ
  obtain ⟨r, hr₁, hrc, hrρ⟩ := exists_singleCubes_rho o hm j
  obtain ⟨g, hg₁, hgρ, hgc⟩ := hU.2 x' (NFin.rho t i).edge ((NFin.rho t i).src_eq.trans ht.symm)
  let o' : O _⦋0⦌ := O.δ 0 r
  have ho' : p.app _ o'.1 = NFin.pt 1 := by
    show p.app _ ((cubeFamilies.{u} d : SSet.{u}).δ 0 r.1) = _
    rw [δ_naturality_apply, hrρ]
    exact (NFin.rho m j).tgt_eq
  let ge : Edge x' (U.δ 0 g) := Edge.mk g hg₁ rfl
  let fe : Edge (U.δ 1 f) x' := Edge.mk f rfl rfl
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq (E := U) (x := U.δ 1 f) (y := U.δ 0 g)
    (Truncated.HomotopyCategory.homMk fe.toTruncated ≫
      Truncated.HomotopyCategory.homMk ge.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff fe ge k).2 hk.symm
  let re : Edge o o' := Edge.mk r hr₁ rfl
  let pg : Edge (X := (O ⊗ U : SSet.{u})) (o, x') (o', U.δ 0 g) :=
    Edge.mk (r, g) (Prod.ext hr₁ hg₁) (Prod.ext rfl rfl)
  let pk : Edge (X := (O ⊗ U : SSet.{u})) (o, U.δ 1 f) (o', U.δ 0 g) :=
    Edge.mk (r, k.edge) (Prod.ext hr₁ k.src_eq) (Prod.ext rfl k.tgt_eq)
  let s₀ := Edge.CompStruct.idComp re
  have st : Edge.CompStruct e₀ pg pk :=
    Edge.CompStruct.mk (X := (O ⊗ U : SSet.{u})) (s₀.simplex, s.simplex) (Prod.ext s₀.d₂ s.d₂)
      (Prod.ext s₀.d₀ s.d₀) (Prod.ext s₀.d₁ s.d₁)
  have hpt : ∀ {e : U _⦋1⦌}, IsCoCartesianEdge qU e → ∀ a : O _⦋0⦌,
      IsCoCartesianEdge q (ev.app _ (O.σ 0 a, e.1)) := fun {e} he a =>
    (isCoCartesianEdge_markedPowers_iff hc e).1 he a
  have hmk : ∀ z : U _⦋0⦌, IsCoCartesianEdge q (ev.app _ (r, (U.σ 0 z).1)) := fun z =>
    (vertex_mem_fullSubcomplex_iff _).1 z.2 r hrc
  refine ⟨_, pg.map E, pk.map E, ?_, ?_, ⟨st.map E⟩, ?_⟩
  · refine isCoCartesianEdge_eval_of_right hc.1 (e := r) (f := g.1) (hpt hgc (O.δ 1 r)) ?_
    exact hmk (U.δ 0 g)
  · refine (hE (r, g)).trans ?_
    rw [hgρ, hrρ]
    refine Eq.trans (b := ComposableArrows.mk₁ (FinPtd.smash.map
      ((FinPtd.rho.{u} t i, FinPtd.rho.{u} m j) : (FinPtd.of.{u} t, FinPtd.of.{u} m) ⟶
        (FinPtd.of.{u} 1, FinPtd.of.{u} 1)))) ?_
      (congrArg ComposableArrows.mk₁ (smash_map_rho_rho i j))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine isCoCartesianEdge_eval_of_left hc.1 (e := r) (f := k.edge.1) ?_ ?_
    · exact hmk (U.δ 1 k.edge)
    · let s₁ := Edge.CompStruct.idComp (Edge.id o')
      let pair : ∀ {a b : U _⦋0⦌}, Edge a b →
          Edge (X := (O ⊗ U : SSet.{u})) (o', a) (o', b) := fun e' =>
        Edge.mk (O.σ 0 o', e'.edge) (Prod.ext (δ_comp_σ_succ_apply (i := 0) o') e'.src_eq)
          (Prod.ext (δ_comp_σ_self_apply (i := 0) o') e'.tgt_eq)
      let T : Edge.CompStruct (pair fe) (pair ge) (pair k) :=
        Edge.CompStruct.mk (X := (O ⊗ U : SSet.{u})) (s₁.simplex, s.simplex)
          (Prod.ext s₁.d₂ s.d₂) (Prod.ext s₁.d₀ s.d₀) (Prod.ext s₁.d₁ s.d₁)
      have hgo : IsCoCartesianEdge q ((pair ge).map E).edge := hpt hgc o'
      have hfo : IsCoCartesianEdge q ((pair fe).map E).edge := h o' ho'
      have hko : IsCoCartesianEdge q ((pair k).map E).edge :=
        (T.map E).d₁ ▸ IsCoCartesianEdge.long_of_triangle hc.1 _ ((T.map E).d₂.symm ▸ hfo)
          ((T.map E).d₀.symm ▸ hgo)
      exact hko

end FieldTheoryResults.DefectTriple

end
