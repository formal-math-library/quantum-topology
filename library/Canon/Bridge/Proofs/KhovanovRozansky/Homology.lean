import Canon.Bridge.Proofs.KhovanovRozansky.CubeChains
import Canon.Lemmas.KhovanovRozansky.LinkHomologyMarks
import Canon.Lemmas.KhovanovRozansky.Rasmussen.RowHomology
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Cube

/-!
# The two link homologies of Khovanov and Rozansky

The homology of the complex of rational vector spaces of an oriented code, in the parity of the
circles of its oriented smoothing, is the homology of the translated code in the other part of the library.

## Main results

* `Canon.Bridge.KhovanovRozansky.nonempty_homology_linkComplex_linearEquiv`: this comparison.
-/

noncomputable section

open CategoryTheory MatrixFactorization
open _root_.KhovanovRozansky.complex (Piece piecesWith)

namespace Canon.Bridge.KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (CubeChain ResolutionChain resolutionDifferential
  factorizationDifferential linkCubeDifferential cubePart resolutionParity
  khovanovRozanskyHomology factorizationCycles factorizationBoundaries complexCycles
  complexBoundaries resolutionPart resolutionShift resolutionHeight EndsAt edgeMap)
open _root_.KhovanovRozansky (linkOrientation)

section Other

variable {n : ℕ} {E : Canon.LinkDiagram}

/-- The differential of the factorizations takes a part of the cube to the next. -/
theorem factorizationDifferential_mem {q : ZMod 2} {i k : ℤ} {g : CubeChain E}
    (hg : g ∈ cubePart n E (q + 1) i (k - (n + 1))) :
    factorizationDifferential n E g ∈ cubePart n E q i k := by
  intro s
  refine ⟨fun h => ?_, ?_⟩
  · show resolutionDifferential E n s (g s) = 0
    rw [(hg s).1 h, map_zero]
  · show resolutionDifferential E n s (g s) ∈ _
    rw [← Canon.LinkHomology.KhovanovRozansky.partProjection_of_mem (hg s).2 |>.trans
        (if_pos ⟨rfl, rfl⟩),
      Canon.LinkHomology.KhovanovRozansky.resolutionDifferential_partProjection,
      show q + 1 + 1 = q by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero],
      show k - (n + 1) - resolutionShift n E s + (n + 1) = k - resolutionShift n E s by ring]
    exact Canon.LinkHomology.KhovanovRozansky.partProjection_mem _ _ _

/-- The boundaries of the factorizations in a degree are the boundaries lying in it. -/
theorem factorizationBoundaries_eq (i j : ℤ) :
    factorizationBoundaries n E i j =
      LinearMap.range (factorizationDifferential n E) ⊓ cubePart n E (resolutionParity E) i j := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨⟨g, rfl⟩, factorizationDifferential_mem hg⟩
  · rintro f ⟨⟨g, rfl⟩, hf⟩
    have h : ∀ s, ∃ y, y ∈ resolutionPart E n s (resolutionParity E + 1)
        (j - resolutionShift n E s - (n + 1)) ∧
          resolutionDifferential E n s y = resolutionDifferential E n s (g s) := fun s =>
      Submodule.mem_map.1
        (Canon.LinkHomology.KhovanovRozansky.mem_resolutionBoundaries_of_mem_range (hf s).2
          ⟨g s, rfl⟩)
    choose y hy hdy using h
    refine ⟨fun s => if resolutionHeight E s = i then y s else 0, fun s => ⟨fun hs => if_neg hs,
      ?_⟩, funext fun s => ?_⟩
    · show (if resolutionHeight E s = i then y s else 0) ∈ _
      split
      · rw [show j - (n + 1) - resolutionShift n E s = j - resolutionShift n E s - (n + 1) by ring]
        exact hy s
      · exact zero_mem _
    · show resolutionDifferential E n s (if resolutionHeight E s = i then y s else 0) =
        resolutionDifferential E n s (g s)
      split
      · exact hdy s
      · next hs => rw [map_zero]; exact ((hf s).1 hs).symm

/-- The homology of a diagram is the iterated homology on the chains of its cube. -/
theorem nonempty_iterHomology_linearEquiv (i j : ℤ) :
    Nonempty (iterHomology (factorizationDifferential n E) (linkCubeDifferential n E)
        (cubePart n E (resolutionParity E) (i - 1) j) (cubePart n E (resolutionParity E) i j)
      ≃ₗ[ℚ] khovanovRozanskyHomology n E i j) := by
  refine Submodule.nonempty_quotient_submoduleOf_linearEquiv (LinearEquiv.refl ℚ _) ?_ ?_
  · refine (Submodule.map_id _).trans ?_
    ext f
    rw [mem_iterCycles, complexCycles, Submodule.mem_inf, factorizationCycles, Submodule.mem_inf,
      Submodule.mem_comap, LinearMap.mem_ker, factorizationBoundaries_eq, Submodule.mem_inf,
      LinearMap.mem_range]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2,
      Canon.LinkHomology.KhovanovRozansky.linkCubeDifferential_mem_part h.1⟩,
      fun h => ⟨h.1.1, h.1.2, h.2.1⟩⟩
  · refine (Submodule.map_id _).trans ?_
    rw [iterBoundaries, complexBoundaries, factorizationBoundaries_eq]
    rfl

end Other

/-- Applying two functors to the terms of a complex one after the other. -/
theorem mapHomologicalComplex_obj_comp {A B C E : Type*} [Category A] [Preadditive A] [Category B]
    [Preadditive B] [Category C] [Preadditive C] [Category E] [Preadditive E] {C' : Type*}
    [Category C'] [Preadditive C'] (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ C') (K : C' ⥤ E) [F.Additive]
    [G.Additive] [H.Additive] [K.Additive] (X : CochainComplex A ℤ) :
    (K.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((((F ⋙ G) ⋙ H).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      ((G ⋙ H ⋙ K).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) :=
  rfl

variable (n : ℕ) (D : Diagram.PD) (o : D.Orientation)

/-- The sign that compares the two sign rules of the cube. -/
def gaugeSign {c : ℕ} (s : Finset (Fin c)) : ℚ :=
  (-1) ^ s.card.choose 2

/-- The two sign rules differ by the change of the comparing sign along an edge. -/
theorem gaugeSign_edge {c : ℕ} (s : Finset (Fin c)) (i : Fin c) :
    gaugeSign s * (-1) ^ (s.filter fun l => l < i).card =
      (-1) ^ (s.filter fun l => i < l).card * gaugeSign (symmDiff s {i}) := by
  classical
  obtain ⟨s₀, hi, hs⟩ : ∃ s₀ : Finset (Fin c), i ∉ s₀ ∧
      ((s = s₀ ∧ symmDiff s {i} = insert i s₀) ∨ (s = insert i s₀ ∧ symmDiff s {i} = s₀)) := by
    refine ⟨s.erase i, by simp, ?_⟩
    by_cases h : i ∈ s
    · refine Or.inr ⟨(Finset.insert_erase h).symm, ?_⟩
      ext l
      by_cases e : l = i <;> simp [Finset.mem_symmDiff, e, h]
    · refine Or.inl ⟨(Finset.erase_eq_of_notMem h).symm, ?_⟩
      ext l
      by_cases e : l = i <;> simp [Finset.mem_symmDiff, e, h]
  have hsum : (s₀.filter fun l => l < i).card + (s₀.filter fun l => i < l).card = s₀.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := s₀) fun l => l < i]
    congr 2
    ext l
    simp only [Finset.mem_filter, not_lt, and_congr_right_iff]
    exact fun hl => ⟨le_of_lt, fun h => lt_of_le_of_ne h fun e => hi (e ▸ hl)⟩
  have hsq : ∀ q : ℕ, ((-1 : ℚ) ^ q) * (-1) ^ q = 1 := fun q => by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hchoose : (insert i s₀).card.choose 2 = s₀.card + s₀.card.choose 2 := by
    rw [Finset.card_insert_of_notMem hi, Nat.choose_succ_succ, Nat.choose_one_right]
  rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [h, gaugeSign, gaugeSign, hchoose, ← hsum, pow_add, pow_add]
    linear_combination (-(-1 : ℚ) ^ ((s.filter fun l => l < i).card) *
      (-1) ^ ((s.filter fun l => l < i).card + (s.filter fun l => i < l).card).choose 2) *
        hsq (s.filter fun l => i < l).card
  · rw [h, gaugeSign, gaugeSign, hchoose, Finset.filter_insert, Finset.filter_insert,
      if_neg (lt_irrefl i), if_neg (lt_irrefl i), ← hsum, pow_add, pow_add]
    linear_combination ((-1 : ℚ) ^ ((s₀.filter fun l => i < l).card) *
      (-1) ^ ((s₀.filter fun l => l < i).card + (s₀.filter fun l => i < l).card).choose 2) *
        hsq (s₀.filter fun l => l < i).card

/-- An edge into a resolution comes from the vertex with that coordinate lowered. -/
theorem edge_vertex (t : Fin D.numCrossings → Bool) (i : Fin D.numCrossings) :
    (EndsAt (D := D.toLinkDiagram o) (vertexEquiv D o t) i ↔ t i = true) ∧
      (t i = true →
        vertexEquiv D o (Function.update t i false) = symmDiff (vertexEquiv D o t) {i}) := by
  constructor
  · refine (iff_congr (mem_vertexEquiv D o) (Iff.of_eq (congrArg (· = false)
      (show (D.toLinkDiagram o).isPositive i = !startsSmooth D o i by
        simp [startsSmooth, isPositive_eq])))).trans ?_
    cases startsSmooth D o i <;> cases t i <;> simp
  · intro h
    ext l
    rw [mem_vertexEquiv, Finset.mem_symmDiff, Finset.mem_singleton, mem_vertexEquiv]
    by_cases e : l = i
    · subst e
      rw [Function.update_self, h]
      cases startsSmooth D o l <;> simp
    · rw [Function.update_of_ne e]
      simp [e]

/-- A splitting over the resolutions with the differentials, gradings and edges of the cube has
the iterated homology of the cube. -/
theorem nonempty_iterHomology_splitting_linearEquiv
    {f : Fin 0 ⊕ Fin 0 → (fullMarking D).Mark (linkOrientation D o)}
    {pot : MvPolynomial (Fin 0 ⊕ Fin 0) ℚ}
    {X : CochainComplex (GradedFactorization ((fullMarking D).Mark (linkOrientation D o)) n
      (MvPolynomial.rename f pot)) ℤ}
    (S : Splitting X (Fin D.numCrossings → Bool))
    [∀ t, Module ℚ (S.obj t).carrier]
    [∀ t, IsScalarTower ℚ (MvPolynomial ((fullMarking D).Mark (linkOrientation D o)) ℚ)
      (S.obj t).carrier]
    (Φ : ∀ t, (S.obj t).carrier ≃ₗ[MvPolynomial ((fullMarking D).Mark (linkOrientation D o)) ℚ]
      (Finset (Fin (Canon.LinkHomology.KhovanovRozansky.numRows (D.toLinkDiagram o))) →
        MvPolynomial ((fullMarking D).Mark (linkOrientation D o)) ℚ))
    (hd : ∀ t x, renameChain D o (Φ t ((S.obj t).d x)) =
      resolutionDifferential (D.toLinkDiagram o) n (vertexEquiv D o t) (renameChain D o (Φ t x)))
    (hhom : ∀ t e j x, (S.obj t).IsHomogeneous e j x ↔ renameChain D o (Φ t x) ∈
      resolutionPart (D.toLinkDiagram o) n (vertexEquiv D o t) e
        (j - resolutionShift n (D.toLinkDiagram o) (vertexEquiv D o t)))
    (hdeg : ∀ t, S.deg t = resolutionHeight (D.toLinkDiagram o) (vertexEquiv D o t))
    (h0 : ∀ t t', (∀ i, t i = false → t' ≠ Function.update t i true) → S.mat t t' = 0)
    (hedge : ∀ t i, t i = false → ∀ x,
      renameChain D o (Φ (Function.update t i true)
          ((S.mat t (Function.update t i true)).1 x)) =
        ((-1 : ℚ) ^ ((vertexEquiv D o t).filter fun l => l < i).card) •
          edgeMap n (D.toLinkDiagram o) i (renameChain D o (Φ t x)))
    (e : ZMod 2) (i j : ℤ) :
    Nonempty (iterHomology S.carrierD S.carrierE (S.carrierPiece e j (i - 1))
        (S.carrierPiece e j i) ≃ₗ[ℚ]
      iterHomology (factorizationDifferential n (D.toLinkDiagram o))
        (linkCubeDifferential n (D.toLinkDiagram o))
        (cubePart n (D.toLinkDiagram o) e (i - 1) j)
        (cubePart n (D.toLinkDiagram o) e i j)) := by
  let Φ' : ∀ t, (S.obj t).carrier ≃ₗ[ℚ] ResolutionChain (D.toLinkDiagram o) := fun t =>
    (show (S.obj t).carrier ≃ₗ[ℚ] _ from
      { toFun := fun x => Φ t x
        map_add' := fun x y => map_add (Φ t) x y
        map_smul' := fun q x =>
          ((congrArg (Φ t) (rat_smul_eq_C_smul
            (ι := (fullMarking D).Mark (linkOrientation D o)) q x)).trans
            ((Φ t).map_smul (MvPolynomial.C q) x)).trans
            (algebraMap_smul (MvPolynomial ((fullMarking D).Mark (linkOrientation D o)) ℚ) q
              (Φ t x))
        invFun := fun y => (Φ t).symm y
        left_inv := (Φ t).left_inv
        right_inv := (Φ t).right_inv }).trans
      ((renameChain D o).trans (LinearEquiv.smulOfUnit
        ((-1 : ℚˣ) ^ (vertexEquiv D o t).card.choose 2)))
  let Ψ : (∀ t, (S.obj t).carrier) ≃ₗ[ℚ] CubeChain (D.toLinkDiagram o) :=
    (LinearEquiv.piCongrRight Φ').trans (LinearEquiv.funCongrLeft ℚ
      (ResolutionChain (D.toLinkDiagram o)) (vertexEquiv D o).symm)
  have hΨ : ∀ v t, Ψ v (vertexEquiv D o t) =
      gaugeSign (vertexEquiv D o t) • renameChain D o (Φ t (v t)) := by
    intro v t
    have key : ∀ t' (_ : t' = t), Φ' t' (v t') = Φ' t (v t) := by
      intro t' h
      subst h
      rfl
    refine (key _ ((vertexEquiv D o).symm_apply_apply t)).trans ?_
    show ((-1 : ℚˣ) ^ (vertexEquiv D o t).card.choose 2) • renameChain D o (Φ t (v t)) = _
    rw [Units.smul_def]
    simp [gaugeSign]
  have hD : ∀ v, Ψ (S.carrierD v) = factorizationDifferential n (D.toLinkDiagram o) (Ψ v) := by
    intro v
    funext s
    obtain ⟨t, rfl⟩ := (vertexEquiv D o).surjective s
    rw [hΨ]
    show _ = resolutionDifferential (D.toLinkDiagram o) n (vertexEquiv D o t)
      (Ψ v (vertexEquiv D o t))
    rw [hΨ, map_smul]
    exact congrArg _ (hd t (v t))
  have hE : ∀ v, Ψ (S.carrierE v) = linkCubeDifferential n (D.toLinkDiagram o) (Ψ v) := by
    intro v
    funext s
    obtain ⟨t', rfl⟩ := (vertexEquiv D o).surjective s
    rw [hΨ]
    refine Eq.trans ?_ (Canon.LinkHomology.KhovanovRozansky.linkCubeDifferential_apply
      (Ψ v) (vertexEquiv D o t')).symm
    have h1 : S.carrierE v t' = ∑ t, (S.mat t t').1 (v t) := S.carrierE_apply v t'
    rw [h1]
    let u : ∀ t, (S.obj t).carrier := v
    rw [map_sum, map_sum, Finset.smul_sum,
      _root_.KhovanovRozansky.Rasmussen.sum_eq_sum_update_false t'
        (fun t => gaugeSign (vertexEquiv D o t') •
          renameChain D o (Φ t' ((S.mat t t').1 (u t)))) ?_]
    · refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : t' l = true
      · rw [if_pos hl, if_pos ((edge_vertex D o t' l).1.2 hl)]
        have key : ∀ t₁ (_ : Function.update (Function.update t' l false) l true = t₁) x,
            renameChain D o (Φ t₁ ((S.mat (Function.update t' l false) t₁).1 x)) =
              ((-1 : ℚ) ^ ((vertexEquiv D o (Function.update t' l false)).filter
                  fun a => a < l).card) •
                edgeMap n (D.toLinkDiagram o) l
                  (renameChain D o (Φ (Function.update t' l false) x)) := by
          intro t₁ h x
          subst h
          exact hedge _ l (Function.update_self _ _ _) x
        have hs : (vertexEquiv D o (Function.update t' l false)).filter (fun a => a < l) =
            (vertexEquiv D o t').filter fun a => a < l := by
          ext a
          simp only [Finset.mem_filter, mem_vertexEquiv, and_congr_left_iff]
          intro ha
          rw [Function.update_of_ne ha.ne]
        have hx : Ψ v (symmDiff (vertexEquiv D o t') {l}) =
            gaugeSign (vertexEquiv D o (Function.update t' l false)) •
              renameChain D o (Φ (Function.update t' l false)
                (u (Function.update t' l false))) :=
          (congrArg (Ψ v) ((edge_vertex D o t' l).2 hl).symm).trans (hΨ v _)
        refine (congrArg (gaugeSign (vertexEquiv D o t') • ·) (key t'
          (by rw [Function.update_idem]; exact Function.update_eq_self_iff.2 hl.symm) _)).trans
          ((smul_smul _ _ _).trans ((congrArg (· • _) ?_).trans ((mul_smul _ _ _).trans
            (congrArg (((-1 : ℚ) ^ ((vertexEquiv D o t').filter fun a => l < a).card) • ·)
              ((map_smul _ _ _).symm.trans (congrArg _ hx.symm))))))
        refine (congrArg (fun q : Finset (Fin D.numCrossings) => _ * (-1 : ℚ) ^ q.card) hs).trans
          ((gaugeSign_edge (vertexEquiv D o t') l).trans ?_)
        exact congrArg (fun q : Finset (Fin D.numCrossings) => _ * gaugeSign q)
          ((edge_vertex D o t' l).2 hl).symm
      · rw [if_neg hl, if_neg (fun h => hl ((edge_vertex D o t' l).1.1 h))]
    · intro t ht
      rw [h0 t t' fun l hl h => ht l (by rw [h, Function.update_self]) (by
        rw [h, Function.update_idem]
        exact (Function.update_eq_self_iff.2 hl.symm).symm)]
      simp
  have hP : ∀ k : ℤ, (S.carrierPiece e j k).map Ψ.toLinearMap =
      cubePart n (D.toLinkDiagram o) e k j := by
    intro k
    ext f
    obtain ⟨v, rfl⟩ := Ψ.surjective f
    rw [Submodule.mem_map_equiv, Ψ.symm_apply_apply]
    show (∀ t, (S.obj t).IsHomogeneous e j (v t) ∧ (S.deg t ≠ k → v t = 0)) ↔
      ∀ s, (resolutionHeight (D.toLinkDiagram o) s ≠ k → Ψ v s = 0) ∧ Ψ v s ∈
        resolutionPart (D.toLinkDiagram o) n s e
          (j - resolutionShift n (D.toLinkDiagram o) s)
    refine (vertexEquiv D o).forall_congr fun {t} => ?_
    have hg : gaugeSign (vertexEquiv D o t) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hΨ]
    refine and_comm.trans (and_congr (imp_congr (Iff.of_eq (congrArg (· ≠ k) (hdeg t))) ?_)
      ((hhom t e j (v t)).trans (Submodule.smul_mem_iff _ hg).symm))
    let x : (S.obj t).carrier := v t
    show x = 0 ↔ gaugeSign (vertexEquiv D o t) • renameChain D o (Φ t x) = 0
    rw [smul_eq_zero_iff_right hg, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]
  exact nonempty_iterHomology_linearEquiv_of_linearEquiv S.carrierD S.carrierE
    (factorizationDifferential n (D.toLinkDiagram o))
    (linkCubeDifferential n (D.toLinkDiagram o)) (S.carrierPiece e j (i - 1))
    (S.carrierPiece e j i) _ _ Ψ hD (fun v _ => hE v) (hP (i - 1)) (hP i)

/-- The homology of the complex of rational vector spaces of an oriented code in the parity of
the circles of its oriented smoothing is that of the translated code. -/
theorem nonempty_homology_linkComplex_linearEquiv (i j : ℤ) :
    Nonempty ((_root_.KhovanovRozansky.linkComplex n D o
        (resolutionParity (D.toLinkDiagram o)) j).homology i ≃ₗ[ℚ]
      khovanovRozanskyHomology n (D.toLinkDiagram o) i j) := by
  have hε : ∀ p : Fin 0 ⊕ Fin 0, (linkOrientation D o).out (Sum.inr p) = (fun _ => false) p :=
    fun p => p.elim (fun i => i.elim0) fun i => i.elim0
  obtain ⟨e₀⟩ := _root_.KhovanovRozansky.nonempty_homology_linearEquiv_linkComplex n D o (fullMarking D)
    (resolutionParity (D.toLinkDiagram o)) i j
  rw [← _root_.KhovanovRozansky.complex.complexWith_eq_complex n (TangleB.PD.ofLinkCode D)
    (linkOrientation D o) (fullMarking D) (fun _ => false) hε (chiParameter D o)]
    at e₀
  obtain ⟨S, Φ, hd, hhom, hdeg, h0, hedge⟩ := exists_splitting_linkDiagram n D o
  let hpot := _root_.KhovanovRozansky.complex.tensorList_piecesWith_fst n (TangleB.PD.ofLinkCode D)
    (linkOrientation D o) (fullMarking D) (fun _ => false) hε
    (chiParameter D o)
  let S' := S.map (ofEqFunctor hpot)
  let inst1 : ∀ t, Module ℚ (S'.obj t).carrier := fun t =>
    Module.compHom _ (algebraMap ℚ (MvPolynomial ((fullMarking D).Mark (linkOrientation D o)) ℚ))
  have inst2 : ∀ t, IsScalarTower ℚ (MvPolynomial ((fullMarking D).Mark (linkOrientation D o)) ℚ) (S'.obj t).carrier := fun t =>
    ⟨fun q p x => by
      change (q • p) • x = (algebraMap ℚ (MvPolynomial ((fullMarking D).Mark (linkOrientation D o)) ℚ) q) • (p • x)
      rw [Algebra.smul_def, mul_smul]⟩
  obtain ⟨e₁⟩ := Splitting.nonempty_homology_linearEquiv_iterHomology S'
    ((fullMarking D).boundaryMark_injective (linkOrientation D o))
    (resolutionParity (D.toLinkDiagram o)) i j
  have hmat : ∀ t t', (S'.mat t t').1 = (S.mat t t').1 := fun t t' =>
    congrArg Subtype.val (Splitting.map_mat S (ofEqFunctor hpot) t t')
  obtain ⟨e₂⟩ := nonempty_iterHomology_splitting_linearEquiv n D o S' Φ hd hhom hdeg
    (fun t t' h => Subtype.ext ((hmat t t').trans (congrArg Subtype.val (h0 t t' h))))
    (fun t l hl x => (congrArg (fun φ => renameChain D o (Φ (Function.update t l true) (φ x)))
      (hmat t (Function.update t l true))).trans (hedge t l hl x))
    (resolutionParity (D.toLinkDiagram o)) i j
  obtain ⟨e₃⟩ := nonempty_iterHomology_linearEquiv (n := n) (E := D.toLinkDiagram o) i j
  unfold _root_.KhovanovRozansky.complex.complexWith at e₀
  rw [mapHomologicalComplex_obj_comp] at e₀
  exact ⟨e₀.symm.trans (e₁.trans (e₂.trans e₃))⟩

end Canon.Bridge.KhovanovRozansky
