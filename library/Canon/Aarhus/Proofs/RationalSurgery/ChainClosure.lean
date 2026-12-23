/-
The modified integral of a chain of Hopf links as a wheeled symmetrisation.
-/
import Canon.Aarhus.Proofs.RationalSurgery.ChainOmega
import Canon.Aarhus.Proofs.RationalSurgery.Chains
import Canon.Aarhus.Proofs.RationalSurgery.GraftPairs
import Canon.Aarhus.Proofs.RationalSurgery.HopfValue
import Canon.Lemmas.Jacobi.GaussianParts.StrutPower
import Canon.Lemmas.Jacobi.GaussianParts.TwoColours
import Canon.Lemmas.Jacobi.StackOnCircles
import Canon.Lemmas.Jacobi.Wheeling.TwoFactorClosure
import Canon.Lemmas.Jacobi.Wheeling.WheeledColours
import Canon.Lemmas.Kontsevich.FramedLift
import Canon.Lemmas.Kontsevich.FramedSplitting

/-!
# Chains close like wheeled symmetrisations

A series of chord diagrams on circles closes like a series of coloured open diagrams when, term
by term, it is the closure of diagrams on strands with the closure of the wheeled symmetrisation
of the other series. This is kept by connected sums with the series of one strand, which become
products with a series at one colour, and by grafting, which becomes the product of two series
that share one colour. By induction along a chain of Hopf links its modified integral closes
like `exp (Λ/2)` times a wheels element at each end.

## Main definitions and results

* `Aarhus.ClosesLikeSeries`: the relation.
* `Aarhus.ClosesLikeSeries.connectedSum`, `Aarhus.ClosesLikeSeries.graft`: its two rules.
* `Aarhus.closesLikeSeries_chain`: the series of a chain.
* `Aarhus.closesLikeChain_of_framedLinkIntegral_eq`: the link with the series of a chain.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts Jacobi.TangleSpace Kontsevich

variable {m : ℕ}

/-- The closing of all the strands. -/
abbrev closeCircles (m : ℕ) : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ]
    TangleSpace ℂ (fun _ : Fin m => SiteKind.circle) :=
  closeStrands ℂ _ (fun _ => SiteKind.circle) (closeAll (Fin m))

/-- `ClosesLikeSeries W X`: each term of `X` is the closure of diagrams on strands that close like
the wheeled symmetrisation of the term of `W`. -/
def ClosesLikeSeries (W : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m)))
    (X : ChordDiagram.Space.Completed ℂ m) : Prop :=
  ∀ d, ∃ u, (u, (X d : ChordDiagram.Space ℂ m)) ∈ closurePairs m ∧
    closeCircles m u =
      closeCircles m (wheeledSymmetrization ℂ m (GradedCompletion.component _ d W))

/-- The map `j_n` sees only the closure. -/
theorem jMap_eq_of_closeCircles_eq (δ : ℂ) (n : ℕ)
    {x y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (h : closeCircles m x = closeCircles m y) :
    LMO.jMap ℂ (fun _ : Fin m => SiteKind.interval) δ n (fun _ => Or.inl rfl) x =
      LMO.jMap ℂ (fun _ : Fin m => SiteKind.interval) δ n (fun _ => Or.inl rfl) y := by
  have key : ∀ z : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval),
      LMO.jMap ℂ (fun _ : Fin m => SiteKind.circle) δ n (fun _ => Or.inr rfl) (closeCircles m z) =
        LMO.jMap ℂ (fun _ : Fin m => SiteKind.interval) δ n (fun _ => Or.inl rfl) z := fun z => by
    induction z using TangleSpace.induction_on with
    | h0 => simp only [map_zero]
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul a z hz => simp only [map_smul, hz]
    | hof D => rw [closeStrands_of, LMO.jMap_of, LMO.jMap_of]
  rw [← key x, ← key y, h]

/-- A series that closes like another has its values under the maps `j_n`. -/
theorem ClosesLikeSeries.jMap_eq
    {W : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m))}
    {X : ChordDiagram.Space.Completed ℂ m} (h : ClosesLikeSeries W X) (δ : ℂ) (n d : ℕ) :
    LMO.jMap ℂ (fun _ : Fin m => SiteKind.interval) δ n (fun _ => Or.inl rfl)
        (wheeledSymmetrization ℂ m (GradedCompletion.component _ d W)) =
      LMO.iota.withLoop ℂ δ n m (X d) := by
  obtain ⟨u, hu, hcl⟩ := h d
  rw [← jMap_eq_of_closeCircles_eq δ n hcl, jMap_of_mem_closurePairs δ n hu]

/-- Placing along the identity changes nothing. -/
theorem embedSites_id_eq (x : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    embedSites ℂ _ (fun _ : Fin m => SiteKind.interval) Function.injective_id.isPartialInv
      (fun _ => rfl) x = x :=
  placeStrands_of_eq_id id Function.injective_id rfl x

/-- A factor on one strand keeps equalities of closures. -/
theorem closeCircles_placeAt_mul_congr (i : Fin m)
    {x y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (h : closeCircles m x = closeCircles m y)
    (z : TangleSpace ℂ (fun _ : Unit => SiteKind.interval)) :
    closeCircles m (placeAt ℂ _ i rfl z * x) = closeCircles m (placeAt ℂ _ i rfl z * y) := by
  have key := closeStrands_embedSites_mul_congr Function.injective_id.isPartialInv
    (isPartialInv_const_unit i) i (fun t _ ht => ht) h z
  rw [embedSites_id_eq, embedSites_id_eq, ← placeAt_eq_embedSites ℂ i z] at key
  exact (closeStrands_mul_comm _ _).trans (key.trans (closeStrands_mul_comm _ _))

/-- The unit placed at a strand is the unit. -/
theorem placeAt_one_eq (i : Fin m) :
    placeAt ℂ (fun _ : Fin m => SiteKind.interval) i rfl 1 = 1 := by
  change placeAt ℂ _ i rfl (TangleSpace.of ℂ _ (TangleDiagram.empty Unit)) =
    TangleSpace.of ℂ _ (TangleDiagram.empty (Fin m))
  rw [placeAt_of]
  refine congrArg (TangleSpace.of ℂ _) (TangleDiagram.mk_legs_congr _ (funext fun s => ?_) ..)
  by_cases hs : s = i
  · subst hs
    exact TangleDiagram.placeAt_legs_self _ _
  · exact TangleDiagram.placeAt_legs_of_ne _ _ hs

/-- The wheeled symmetrisation of the unit is the unit. -/
theorem wheeledSymmetrization_one (i : Fin m) : wheeledSymmetrization ℂ m 1 = 1 := by
  rw [← map_one (atColour ℂ i), wheeledSymmetrization_atColour, wheelingMap_one,
    lineSymmetrization_one, placeAt_one_eq]

/-- The unit series closes like the unit series. -/
theorem closesLikeSeries_one : ClosesLikeSeries (m := 1) 1 1 := fun d => by
  rw [GradedCompletion.component_one, ChordDiagram.Space.Completed.one_apply]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [if_pos rfl, if_pos rfl]
    have h : IsChordNaming (TangleDiagram.empty (Fin 1)) (fun _ => 0) := fun l => l.elim
    have : IsEmpty (TangleDiagram.empty (Fin 1)).V := inferInstanceAs (IsEmpty Empty)
    have h' := of_mem_closurePairs (TangleDiagram.empty (Fin 1)) _ h
    refine ⟨_, ?_, (congrArg _ (wheeledSymmetrization_one 0)).symm⟩
    convert h' using 2
    · rfl
    · exact ChordDiagram.Space.one_eq_of.trans
        (ChordDiagram.Space.ofWords_of_isCode ℂ (isCode_map_legs _ h)).symm
  · rw [if_neg hd.ne', if_neg hd.ne']
    exact ⟨0, (closurePairs 1).zero_mem, by simp only [map_zero]⟩

/-- **Connected sums**: a series joined to a circle becomes a factor at its colour. -/
theorem ClosesLikeSeries.connectedSum
    {W : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m))}
    {X : ChordDiagram.Space.Completed ℂ m} (h : ClosesLikeSeries W X) (i : Fin m)
    {b : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))}
    {x : ChordDiagram.Space.Completed ℂ 1}
    (hx : ∀ (e : ℕ) (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)),
      TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
          (ofChordSpace ℂ (x e : ChordDiagram.Space ℂ 1)) y =
        placeAt ℂ _ i rfl (lineSymmetrization ℂ
          (wheelingMap ℂ () (Or.inl rfl) (GradedCompletion.component _ e b))) * y) :
    ClosesLikeSeries (GradedCompletion.map (atColour ℂ i) (atColour_mem_degreePart i) b * W)
      (ChordDiagram.Space.Completed.connectedSum i x X) := fun d => by
  choose u hu hcl using h
  refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
      (ofChordSpace ℂ (x p.1 : ChordDiagram.Space ℂ 1)) (u p.2), ?_, ?_⟩
  · rw [ChordDiagram.Space.Completed.connectedSum_apply, prod_mk_sum]
    exact Submodule.sum_mem _ fun p _ => connSum_mem_closurePairs i _ (hu p.2)
  · rw [GradedCompletion.component_mul, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hx, closeCircles_placeAt_mul_congr i (hcl p.2), ← wheeledSymmetrization_atColour,
      GradedCompletion.component_map]
    refine (closeStrands_wheeledSymmetrization_mul ℂ i (P := ∅) (Q := Finset.univ.erase i)
      (Finset.notMem_empty i) (Finset.notMem_erase i _) (Finset.disjoint_empty_left _) ?_ ?_).symm
    · exact recolour_mem_legsOnly unitKinds_eq (isPartialInv_const_unit i) (fun _ => by simp) _
    · refine legsOnly_mono ?_ (mem_legsOnly_univ _)
      simp [Finset.insert_erase]

/-- The two colours of a graft are in increasing order. -/
theorem strictMono_castSucc_last {k : ℕ} (i : Fin k) : StrictMono ![i.castSucc, Fin.last k] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [Fin.castSucc_lt_last]

/-- **Grafts**: a graft becomes the product of two series that share one colour. -/
theorem ClosesLikeSeries.graft {k : ℕ} (i : Fin k)
    {V : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds 2))}
    {T : ChordDiagram.Space.Completed ℂ 2}
    (hT : ∀ d, (wheeledSymmetrization ℂ 2 (GradedCompletion.component _ d V),
      (T d : ChordDiagram.Space ℂ 2)) ∈ closurePairs 2)
    {W : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds k))}
    {X : ChordDiagram.Space.Completed ℂ k} (h : ClosesLikeSeries W X) :
    ClosesLikeSeries
      (GradedCompletion.map (recolourHom ![i.castSucc, Fin.last k])
          (recolourHom_mem_degreePart _) V *
        GradedCompletion.map (recolourHom Fin.castSucc) (recolourHom_mem_degreePart _) W)
      (ChordDiagram.Space.Completed.graft i T X) := fun d => by
  choose u hu hcl using h
  set he := (injective_castSucc_last i).isPartialInv
  set hs := (Fin.castSucc_injective k).isPartialInv
  refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
    placeStrands ![i.castSucc, Fin.last k] (injective_castSucc_last i)
        (wheeledSymmetrization ℂ 2 (GradedCompletion.component _ p.1 V)) *
      placeStrands Fin.castSucc (Fin.castSucc_injective k) (u p.2), ?_, ?_⟩
  · rw [ChordDiagram.Space.Completed.graft_apply, prod_mk_sum]
    exact Submodule.sum_mem _ fun p _ => graft_mem_closurePairs i (hT p.1) (hu p.2)
  · rw [GradedCompletion.component_mul, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [GradedCompletion.component_map, GradedCompletion.component_map]
    refine ((closeStrands_mul_comm _ _).trans ((closeStrands_embedSites_mul_congr hs he i
      (fun t a hta => ?_) (hcl p.2) _).trans (closeStrands_mul_comm _ _))).trans ?_
    · fin_cases a
      · exact Fin.castSucc_injective k hta
      · exact absurd hta (Fin.castSucc_lt_last t).ne
    rw [← wheeledSymmetrization_recolourHom hs Fin.strictMono_castSucc,
      ← wheeledSymmetrization_recolourHom he (strictMono_castSucc_last i)]
    refine (closeStrands_wheeledSymmetrization_mul ℂ i.castSucc (P := {Fin.last k})
      (Q := (Finset.univ.map Fin.castSuccEmb).erase i.castSucc)
      (by simp [(Fin.castSucc_lt_last i).ne]) (Finset.notMem_erase _ _)
      (by simp [Fin.castSucc_ne_last]) ?_ ?_).symm
    · rw [recolourHom, AlgHom.ofLinearMap_apply]
      refine recolour_mem_legsOnly (colourKinds_eq 2) he (fun s => ?_) _
      fin_cases s <;> simp
    · rw [recolourHom, AlgHom.ofLinearMap_apply]
      refine recolour_mem_legsOnly (colourKinds_eq k) hs (fun s => ?_) _
      simp

/-! ### The factors -/

variable (i : Fin m) (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))

/-- Powers of the chord on a strand. -/
theorem connSum_closedTheta_pow (e : ℕ) :
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl) (closedTheta ^ e) y =
      placeAt ℂ _ i rfl (lineSymmetrization ℂ (wheelingMap ℂ () (Or.inl rfl)
        ((TangleSpace.of ℂ _ SmallDiagram.strut : OpenSpace ℂ) ^ e))) * y := by
  have : Fact (∀ s : Fin m, (fun _ : Fin m => SiteKind.interval) s = SiteKind.interval ∨
      (fun _ : Fin m => SiteKind.interval) s = SiteKind.asterisk) := ⟨fun _ => Or.inl rfl⟩
  rw [lineSymmetrization_wheelingMap_strut_pow, lineSymmetrization_strut]
  induction e with
  | zero =>
    rw [pow_zero, pow_zero, placeAt_one_eq, one_mul]
    exact connSum_empty_left ℂ _ _ _ _
  | succ e ih =>
    rw [pow_succ', pow_succ']
    refine (connSum_connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl) _ _ _).trans ?_
    rw [ih]
    have h := connSum_closeIntervalAt_eq_placeAt_mul ℂ (fun _ : Fin m => SiteKind.interval) i rfl
      (TangleSpace.of ℂ _ SmallDiagram.strut)
      (placeAt ℂ _ i rfl
        ((TangleSpace.of ℂ _ SmallDiagram.strut :
          TangleSpace ℂ (fun _ : Unit => SiteKind.interval)) ^ e) * y)
    rw [closeIntervalAt_of] at h
    refine h.trans ((mul_assoc _ _ _).symm.trans ?_)
    exact congrArg (· * y) (placeAt_mul ℂ _ i rfl _ _).symm

/-- The strut, as an open diagram. -/
abbrev openStrut : OpenSpace ℂ :=
  TangleSpace.of ℂ _ SmallDiagram.strut

/-- The series `exp (s ⌢)` of open diagrams. -/
def strutExp (s : ℂ) :
    GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)) :=
  GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1
    ⟨s • openStrut, Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, by decide, rfl⟩)⟩)

/-- **The factor of a framing**: `exp (s θ)` on a strand is `exp (s ⌢)`. -/
theorem connSum_expTheta (s : ℂ) (e : ℕ) :
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
        (ofChordSpace ℂ (framedIntegral.expTheta s e : ChordDiagram.Space ℂ 1)) y =
      placeAt ℂ _ i rfl (lineSymmetrization ℂ (wheelingMap ℂ () (Or.inl rfl)
        (GradedCompletion.component _ e (strutExp s)))) * y := by
  have hθ : ofChordSpace ℂ (framedIntegral.expTheta s e : ChordDiagram.Space ℂ 1) =
      (s ^ e / (e.factorial : ℂ)) • closedTheta ^ e := by
    unfold framedIntegral.expTheta
    rw [map_smul]
    congr 1
    induction e with
    | zero => rw [pow_zero, pow_zero, ofChordSpace_one]
    | succ e ih =>
      rw [pow_succ, pow_succ, ofChordSpace_mul, ih, ofChordSpace_of_mk]
      congr 1
      exact of_chordTangle_theta ℂ _
  rw [hθ, strutExp, GradedCompletion.component_exp_ofHomogeneous_one]
  have hpow : (s • openStrut) ^ e = s ^ e • openStrut ^ e := by
    rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def]
  dsimp only
  erw [hpow]
  simp only [map_smul, LinearMap.smul_apply, connSum_closedTheta_pow, smul_mul_assoc, smul_smul]
  congr 1
  simp [div_eq_inv_mul]

/-- **The factor `ν`**: on a strand it is the wheels element. -/
theorem connSum_finalFramedIntegral_hump (e : ℕ) :
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
        (ofChordSpace ℂ (finalFramedIntegral hump 0 e : ChordDiagram.Space ℂ 1)) y =
      placeAt ℂ _ i rfl (lineSymmetrization ℂ (wheelingMap ℂ () (Or.inl rfl)
        (GradedCompletion.component _ e (wheelsElement ℂ)))) * y := by
  have : Fact (∀ s : Fin m, (fun _ : Fin m => SiteKind.interval) s = SiteKind.interval ∨
      (fun _ : Fin m => SiteKind.interval) s = SiteKind.asterisk) := ⟨fun _ => Or.inl rfl⟩
  have h2 := congrArg (GradedCompletion.component _ e)
    (ofCompletedChordSpace_finalFramedIntegral_eq_wheels hump Invariance.isMorse_hump
      Invariance.unknot_isotopic_hump.symm)
  rw [component_ofCompletedChordSpace] at h2
  rw [wheelingMap_component_wheelsElement, h2,
    ← connSum_closeIntervalAt_eq_placeAt_mul ℂ (fun _ : Fin m => SiteKind.interval) i rfl]
  refine congrArg (fun c => TangleSpace.connSum ℂ _ i _ c y) ?_
  rw [lineSymmetrization, closeIntervalAt_symmetrizationAt (hs := rfl)]
  exact GradedCompletion.component_mapL _ _ _ _

/-! ### The algebra of the quadratics -/

section quadratics

variable {p q : ℕ}

/-- The quadratic of a sum of matrices. -/
theorem quadraticExp_add (A B : Matrix (Colour q) (Colour q) ℂ) :
    quadraticExp (A + B) = quadraticExp A * quadraticExp B := by
  rw [quadraticExp, quadraticExp, quadraticExp, ← GradedCompletion.exp_add
    (by rw [GradedCompletion.component_ofHomogeneous, if_neg (by simp)])
    (by rw [GradedCompletion.component_ofHomogeneous, if_neg (by simp)])
    (coloured_mul_comm _ _), ← map_add]
  refine congrArg _ (congrArg _ (Subtype.ext ?_))
  simp [add_smul, Finset.sum_add_distrib]

/-- The quadratic after a change of colours. -/
theorem map_recolourHom_quadraticExp (f : Colour p → Colour q)
    (A : Matrix (Colour p) (Colour p) ℂ) :
    GradedCompletion.map (recolourHom f) (recolourHom_mem_degreePart f) (quadraticExp A) =
      quadraticExp (∑ x, ∑ y, Matrix.single (f x) (f y) (A x y)) := by
  rw [quadraticExp, quadraticExp, GradedCompletion.map_exp]
  refine congrArg _ (GradedCompletion.ext fun d => ?_)
  rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs with hd
  · simp only [map_smul, map_sum, recolourHom_colouredStrut]
    have hsingle : ∀ (u v : Colour q) (c : ℂ),
        ∑ x, ∑ y, Matrix.single u v c x y • colouredStrut ℂ x y = c • colouredStrut ℂ u v :=
      fun u v c => by simp [Matrix.single_apply, ite_smul, ite_and]
    have hlin : ∀ (M : Colour p → Matrix (Colour q) (Colour q) ℂ),
        ∑ x, ∑ y, (∑ a, M a) x y • colouredStrut ℂ x y =
          ∑ a, ∑ x, ∑ y, M a x y • colouredStrut ℂ x y := fun M => by
      simp only [Matrix.sum_apply, Finset.sum_smul]
      rw [Finset.sum_comm (s := Finset.univ (α := Colour p))]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    simp only [hlin, hsingle]
  · exact map_zero _

/-- A framing at a colour is a quadratic. -/
theorem map_atColour_strutExp (c : Colour q) (s : ℂ) :
    GradedCompletion.map (atColour ℂ c) (atColour_mem_degreePart c) (strutExp s) =
      quadraticExp (Matrix.single c c (2 * s)) := by
  rw [strutExp, quadraticExp, GradedCompletion.map_exp]
  refine congrArg _ (GradedCompletion.ext fun d => ?_)
  rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs with hd
  · simp [map_smul, atColour_strut, Matrix.single_apply, ite_smul, ite_and, smul_smul]
  · exact map_zero _

/-- The coloured strut between two colours has no direction. -/
theorem colouredStrut_one_zero :
    colouredStrut ℂ (1 : Colour 2) 0 = colouredStrut ℂ (0 : Colour 2) 1 := by
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (Equiv.refl _)
    (show (SmallDiagram.strandChord (1 : Colour 2) 0).L ≃
      (SmallDiagram.strandChord (0 : Colour 2) 1).L from (Equiv.swap 0 1 : Fin 2 ≃ Fin 2))
    (fun z => ?_) fun s => ?_)
  · rcases z with ⟨v, -⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · fin_cases s <;> exact SiteKind.SameLegs.of_eq _ rfl

/-- The doubled series of `exp (⌢/2)` is the quadratic of the matrix of ones. -/
theorem doubledColours_halfStrutPower (d : ℕ) :
    doubledColours ℂ (halfStrutPower ℂ d) =
      GradedCompletion.component _ d (quadraticExp (!![1, 1; 1, 1] : Matrix (Colour 2) _ ℂ)) := by
  have hsum : (∑ x : Colour 2, ∑ y : Colour 2,
      (!![1, 1; 1, 1] : Matrix (Colour 2) (Colour 2) ℂ) x y • colouredStrut ℂ x y) =
        doubledColours ℂ (TangleSpace.of ℂ _ SmallDiagram.strut) := by
    have : Fact (∀ s : Colour 2, colourKinds 2 s = SiteKind.interval ∨
        colourKinds 2 s = SiteKind.asterisk) := ⟨colourKinds_free 2⟩
    have hc : ∀ c : Colour 2, colourHom ℂ (colourKinds 2) c rfl
        (TangleSpace.of ℂ _ SmallDiagram.strut) = colouredStrut ℂ c c := fun c =>
      (colourHom_apply _ _ _ _ _).trans ((union_one_eq_atColour c _).trans (atColour_strut c))
    have hd := doubling_colourHom_strut ℂ (colourKinds 2) (x := 0) (y := 1) (by decide) rfl rfl
    rw [hc, hc] at hd
    have hs : TangleSpace.of ℂ (colourKinds 2)
        (TangleDiagram.struts (0 : Colour 2) 1 (by decide) 1) = colouredStrut ℂ 0 1 := by
      refine (TangleSpace.of_iso (TangleDiagram.Iso.of_pair
        (D := TangleDiagram.struts (0 : Colour 2) 1 (by decide) 1)
        (E := SmallDiagram.strandChord (0 : Colour 2) 1) (Equiv.refl _)
        (show (TangleDiagram.struts (0 : Colour 2) 1 (by decide) 1).L ≃
          (SmallDiagram.strandChord (0 : Colour 2) 1).L from
            (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2))
        (fun z => ?_) fun s => ?_)).symm
      · rcases z with ⟨v, -⟩ | (l | l)
        · exact v.elim
        all_goals fin_cases l; rfl
      · fin_cases s <;> exact SiteKind.SameLegs.of_eq _ rfl
    rw [doubledColours, LinearMap.comp_apply, ← atColour_eq_embedSites, atColour_strut, hd, hs]
    simp [Fin.sum_univ_two, colouredStrut_one_zero, two_smul]
    abel
  have hpow : ∀ e, doubledColours ℂ ((TangleSpace.of ℂ _ SmallDiagram.strut : OpenSpace ℂ) ^ e) =
      doubledColours ℂ (TangleSpace.of ℂ _ SmallDiagram.strut) ^ e := fun e => by
    have : Fact (∀ s : Colour 2, colourKinds 2 s = SiteKind.interval ∨
        colourKinds 2 s = SiteKind.asterisk) := ⟨colourKinds_free 2⟩
    simp only [doubledColours, LinearMap.comp_apply, ← atColour_eq_embedSites, map_pow]
    exact map_pow (doublingAlgHom (colourKinds 2) 0 1 rfl rfl) _ e
  rw [GaussianParts.component_quadraticExp, hsum, halfStrutPower, map_smul, hpow, mul_inv,
    inv_pow, mul_comm]

end quadratics

/-! ### Chains -/

/-- Series joined to the old circles of a graft go to the grafted series. -/
theorem foldr_connectedSum_graft {k : ℕ} (v : ChordDiagram.Space.Completed ℂ 1) (i : Fin k)
    (T : ChordDiagram.Space.Completed ℂ 2) (X : ChordDiagram.Space.Completed ℂ k)
    (l : List (Fin k)) :
    (l.map Fin.castSucc).foldr (fun j x => ChordDiagram.Space.Completed.connectedSum j v x)
        (ChordDiagram.Space.Completed.graft i T X) =
      ChordDiagram.Space.Completed.graft i T
        (l.foldr (fun j x => ChordDiagram.Space.Completed.connectedSum j v x) X) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.foldr_cons, ih, List.foldr_cons,
      ChordDiagram.Space.Completed.connectedSum_castSucc_graft]

/-- The matrix of a chain, one entry longer. -/
theorem complexChain_succ {l : ℕ} (a : Fin (l + 2) → ℤ) :
    complexChain a =
      Matrix.single (Fin.last (l + 1)) (Fin.last (l + 1)) (a (Fin.last (l + 1)) : ℂ) +
        (Matrix.single (Fin.last l).castSucc (Fin.last l).castSucc (-1) +
          (Matrix.single (Fin.last (l + 1)) (Fin.last (l + 1)) (-1) +
            (∑ x, ∑ y, Matrix.single (![(Fin.last l).castSucc, Fin.last (l + 1)] x)
                (![(Fin.last l).castSucc, Fin.last (l + 1)] y)
                ((!![1, 1; 1, 1] : Matrix (Colour 2) (Colour 2) ℂ) x y) +
              ∑ x, ∑ y, Matrix.single x.castSucc y.castSucc
                (complexChain (Fin.init a) x y)))) := by
  ext u v
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.single_apply, Fin.sum_univ_two]
  induction u using Fin.lastCases with
  | last =>
    induction v using Fin.lastCases with
    | last =>
      simp [Matrix.chain, (Fin.castSucc_lt_last (Fin.last l)).ne, Fin.castSucc_ne_last]
    | cast v =>
      rw [show complexChain a _ _ = ((Matrix.chain a _ _ : ℤ) : ℂ) from rfl,
        (Matrix.chain_isSymm a).apply v.castSucc (Fin.last (l + 1)), Matrix.chain_castSucc_last]
      by_cases hv : v = Fin.last l <;> simp [hv, eq_comm, Fin.castSucc_ne_last]
  | cast u =>
    induction v using Fin.lastCases with
    | last =>
      rw [show complexChain a _ _ = ((Matrix.chain a _ _ : ℤ) : ℂ) from rfl,
        Matrix.chain_castSucc_last]
      by_cases hu : u = Fin.last l <;> simp [hu, eq_comm, Fin.castSucc_ne_last]
    | cast v =>
      rw [show complexChain a _ _ = ((Matrix.chain a _ _ : ℤ) : ℂ) from rfl,
        Matrix.chain_castSucc_castSucc]
      by_cases hu : u = Fin.last l <;> by_cases hv : v = Fin.last l <;>
        simp [hu, hv, eq_comm, Fin.castSucc_ne_last, Finset.sum_ite_eq, ite_and]

/-- The factor `ν` is invertible. -/
theorem isUnit_finalFramedIntegral_hump : IsUnit (finalFramedIntegral hump 0) := by
  rw [finalFramedIntegral_eq_inverse_of_isotopic_unknot hump Invariance.isMorse_hump
    Invariance.unknot_isotopic_hump.symm, ← framedIntegral_hump_zero_eq_toFramed]
  exact (isUnit_framedIntegral hump 0).ringInverse

variable {H₀ : ChordDiagram.Space.Completed ℂ 2}
  (hH : ∀ d, (wheeledSymmetrization ℂ 2 (doubledColours ℂ (halfStrutPower ℂ d)),
    (ChordDiagram.Space.Completed.connectedSum 0 (framedIntegral.expTheta (1 / 2))
      (ChordDiagram.Space.Completed.connectedSum 1 (framedIntegral.expTheta (1 / 2)) H₀) d :
        ChordDiagram.Space ℂ 2)) ∈ closurePairs 2)

/-- A series at a colour, carried to another colour. -/
theorem map_recolourHom_map_atColour {p q : ℕ} (f : Colour p → Colour q) (c : Colour p)
    (b : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))) :
    GradedCompletion.map (recolourHom f) (recolourHom_mem_degreePart f)
        (GradedCompletion.map (atColour ℂ c) (atColour_mem_degreePart c) b) =
      GradedCompletion.map (atColour ℂ (f c)) (atColour_mem_degreePart (f c)) b :=
  GradedCompletion.ext fun d => by
    rw [GradedCompletion.component_map, GradedCompletion.component_map,
      GradedCompletion.component_map, recolourHom_atColour]

include hH in
/-- The series of a chain on a series `x` of one circle, with `ν` at the last circle taken off,
closes like `exp (Λ/2)` times the series `b` of open diagrams of `x` at the first end. -/
theorem exists_closesLikeSeries_chain {x : ChordDiagram.Space.Completed ℂ 1}
    {b : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))}
    (hx : ∀ (e : ℕ) (y : TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval)),
      TangleSpace.connSum ℂ (fun _ : Fin 1 => SiteKind.interval) 0 (Or.inl rfl)
          (ofChordSpace ℂ (x e : ChordDiagram.Space ℂ 1)) y =
        placeAt ℂ _ 0 rfl (lineSymmetrization ℂ
          (wheelingMap ℂ () (Or.inl rfl) (GradedCompletion.component _ e b))) * y)
    {l : ℕ} (a : Fin (l + 1) → ℤ) :
    ∃ Y : ChordDiagram.Space.Completed ℂ (l + 1),
      (List.finRange (l + 1)).foldr
          (fun i x =>
            ChordDiagram.Space.Completed.connectedSum i (finalFramedIntegral hump 0) x)
          (chainSeries (ChordDiagram.Space.Completed.connectedSum 0
            (Ring.inverse (finalFramedIntegral hump 0)) H₀) a x) =
        ChordDiagram.Space.Completed.connectedSum (Fin.last l) (finalFramedIntegral hump 0) Y ∧
      ClosesLikeSeries (quadraticExp (complexChain a) *
        GradedCompletion.map (atColour ℂ 0) (atColour_mem_degreePart 0) b) Y := by
  set ν := finalFramedIntegral hump 0 with hν
  induction l with
  | zero =>
    refine ⟨ChordDiagram.Space.Completed.connectedSum 0
      (framedIntegral.expTheta ((a 0 : ℂ) / 2)) x, by simp [List.finRange_succ, chainSeries], ?_⟩
    have h1 := closesLikeSeries_one.connectedSum 0 (b := b) (x := x) hx
    have h2 := h1.connectedSum 0 (b := strutExp ((a 0 : ℂ) / 2))
      (x := framedIntegral.expTheta ((a 0 : ℂ) / 2)) fun e y => connSum_expTheta 0 y _ e
    rw [mul_one, map_atColour_strutExp] at h2
    rw [← ChordDiagram.Space.Completed.mul_eq_connectedSum x 1, mul_one] at h2
    convert h2 using 3
    ext u v
    fin_cases u
    fin_cases v
    simp [Matrix.chain]
    ring
  | succ l ih =>
    obtain ⟨Y, hY, hcl⟩ := ih (Fin.init a)
    set k' := Fin.last (l + 1)
    set kk := (Fin.last l).castSucc
    refine ⟨ChordDiagram.Space.Completed.connectedSum k'
      (framedIntegral.expTheta ((a k' : ℂ) / 2))
      (ChordDiagram.Space.Completed.graft (Fin.last l) H₀ Y), ?_, ?_⟩
    · rw [ChordDiagram.Space.Completed.foldr_connectedSum_perm (fun _ => ν)
        (List.Perm.of_eq (List.finRange_succ_last (n := l + 1)))]
      rw [List.foldr_append, List.foldr_cons, List.foldr_nil, chainSeries,
        ChordDiagram.Space.Completed.connectedSum_connectedSum_comm,
        ChordDiagram.Space.Completed.foldr_connectedSum_comm,
        ChordDiagram.Space.Completed.foldr_connectedSum_comm, foldr_connectedSum_graft, hY,
        ← ChordDiagram.Space.Completed.connectedSum_castSucc_graft,
        ← ChordDiagram.Space.Completed.connectedSum_castSucc_self_graft,
        ← ChordDiagram.Space.Completed.connectedSum_mul (Fin.last l).castSucc,
        Ring.mul_inverse_cancel ν isUnit_finalFramedIntegral_hump,
        ChordDiagram.Space.Completed.connectedSum_one,
        ChordDiagram.Space.Completed.connectedSum_connectedSum_comm]
    · have hT : ∀ d, (wheeledSymmetrization ℂ 2 (GradedCompletion.component _ d
          (quadraticExp (!![1, 1; 1, 1] : Matrix (Colour 2) (Colour 2) ℂ))),
          (ChordDiagram.Space.Completed.connectedSum 0 (framedIntegral.expTheta (1 / 2))
            (ChordDiagram.Space.Completed.connectedSum 1 (framedIntegral.expTheta (1 / 2)) H₀) d :
              ChordDiagram.Space ℂ 2)) ∈ closurePairs 2 := fun d =>
        doubledColours_halfStrutPower d ▸ hH d
      have h1 := hcl.graft (Fin.last l) hT
      have h2 := h1.connectedSum k' (b := strutExp (-1 / 2))
        (x := framedIntegral.expTheta (-1 / 2)) fun e y => connSum_expTheta k' y _ e
      have h3 := h2.connectedSum kk (b := strutExp (-1 / 2))
        (x := framedIntegral.expTheta (-1 / 2)) fun e y => connSum_expTheta kk y _ e
      have h4 := h3.connectedSum k' (b := strutExp ((a k' : ℂ) / 2))
        (x := framedIntegral.expTheta ((a k' : ℂ) / 2)) fun e y => connSum_expTheta k' y _ e
      have hzero : (-1 / 2 : ℂ) + 1 / 2 = 0 := by ring
      rw [ChordDiagram.Space.Completed.connectedSum_last_graft,
        ChordDiagram.Space.Completed.connectedSum_castSucc_self_graft,
        ChordDiagram.Space.Completed.connectedSum_connectedSum_comm (1 : Fin 2) 0,
        ← ChordDiagram.Space.Completed.connectedSum_mul,
        ← framedIntegral.expTheta_add, hzero, framedIntegral.expTheta_zero,
        ChordDiagram.Space.Completed.connectedSum_one,
        ← ChordDiagram.Space.Completed.connectedSum_mul, ← framedIntegral.expTheta_add, hzero,
        framedIntegral.expTheta_zero, ChordDiagram.Space.Completed.connectedSum_one] at h4
      rw [map_mul, map_recolourHom_quadraticExp, map_recolourHom_quadraticExp,
        map_recolourHom_map_atColour, map_atColour_strutExp, map_atColour_strutExp,
        map_atColour_strutExp, show (2 : ℂ) * (-1 / 2) = -1 by ring,
        show (2 : ℂ) * ((a k' : ℂ) / 2) = (a k' : ℂ) by ring] at h4
      simp only [← mul_assoc, ← quadraticExp_add] at h4
      rw [complexChain_succ a]
      rw [Fin.castSucc_zero] at h4
      convert h4 using 3

include hH in
/-- **The series of a chain closes like `exp (Λ/2)` times a wheels element at each end.** -/
theorem closesLikeSeries_chain {l : ℕ} (a : Fin (l + 1) → ℤ) :
    ClosesLikeSeries (openChainSeries a)
      ((List.finRange (l + 1)).foldr
        (fun i x => ChordDiagram.Space.Completed.connectedSum i (finalFramedIntegral hump 0) x)
        (chainSeries (ChordDiagram.Space.Completed.connectedSum 0
          (Ring.inverse (finalFramedIntegral hump 0)) H₀) a (finalFramedIntegral hump 0))) := by
  obtain ⟨Y, hY, hcl⟩ := exists_closesLikeSeries_chain hH (b := wheelsElement ℂ)
    (fun e y => connSum_finalFramedIntegral_hump 0 y e) a
  rw [hY]
  have h := hcl.connectedSum (Fin.last l) (b := wheelsElement ℂ)
    (x := finalFramedIntegral hump 0) fun e y => connSum_finalFramedIntegral_hump _ y e
  rw [map_atColour_wheelsElement, map_atColour_wheelsElement, coloured_mul_comm, mul_assoc] at h
  convert h using 1
  simp [openChainSeries]

include hH in
/-- **A link with the series of a chain closes like the chain.** -/
theorem closesLikeChain_of_framedLinkIntegral_eq {l : ℕ} (a : Fin (l + 1) → ℤ)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (l + 1))
    (hL : framedLinkIntegral L =
      chainSeries (ChordDiagram.Space.Completed.connectedSum 0
        (Ring.inverse (finalFramedIntegral hump 0)) H₀) a (finalFramedIntegral hump 0)) :
    ClosesLikeChain a L := fun δ n d => by
  have hν : LMO.modifiedIntegral.nu = finalFramedIntegral hump 0 := by
    rw [finalFramedIntegral_eq_inverse_of_isotopic_unknot hump Invariance.isMorse_hump
      Invariance.unknot_isotopic_hump.symm, ← framedIntegral_hump_zero_eq_toFramed]
    rfl
  rw [(closesLikeSeries_chain hH a).jMap_eq δ n d, LMO.modifiedIntegral, hL, hν]

end Aarhus

end
