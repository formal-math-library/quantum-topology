import Canon.FoamCategories.Webster.Proofs.CupCapClasses.CupStep
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.Weights

/-!
# The values of a cap at a triple and the pairings with it

When the values at a triple `t` above are the pairings of the map of the cap with `t`, the pairing
with `t` after the map of the cap is the combination of the pairings with the triples below with
the coefficients of the class of the cup, as functionals on the whole completed module. So a map
of rows that carries pairings to pairings and commutes with the cap carries the values.

## Main results

* `FloerLinks.Webster.IsCapValue.comp_eq_sum`
* `FloerLinks.Webster.capValue_eq_of_push`
* `FloerLinks.Webster.IsCapValue.addStrand`, `FloerLinks.Webster.IsCapValue.addRed`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup RibbonDiagramB

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

omit [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- Two pairings with one triple are equal. -/
theorem IsGramFunctional.unique {n : ℕ} {r : Fin n → (I → ℕ) × Bool} {ν : Multiset I}
    {s : StendhalTriple (labels C w r) ν} {Φ Ψ : Completion col r →ₗ[QSeries] QSeries}
    (hΦ : IsGramFunctional Q D col r s Φ) (hΨ : IsGramFunctional Q D col r s Ψ) : Φ = Ψ :=
  completion_functional_ext fun μ t => by
    by_cases hμ : μ = ν
    · subst hμ
      rw [hΦ.same t, hΨ.same t]
    · rw [hΦ.other μ hμ t, hΨ.other μ hμ t]

section Sum

variable {n : ℕ} {r : Fin (n + 2) → (I → ℕ) × Bool} {j : Fin (n + 1)}
  {h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)} {ν : Multiset I}
  [Module.Finite k (RestrictScalars k
    (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j))
    (capBimodule C Q D w (labels C w r) j ν).carrier)]
  {t : StendhalTriple (labels C w (r ∘ gapSkip j)) ν}

omit [NeZero D] in
/-- **The pairing with `t` after the cap** is the combination of the pairings below. -/
theorem IsCapValue.comp_eq_sum (hw : C.IsLongestWord w)
    (hvec : ∀ a, col.signedVec a ∈ (endObj col a).obj.weight (endWeight a (C := C) (w := w)))
    (hval : IsCapValue Q D col r j h ν t)
    {b : StendhalTriple (labels C w r) (ν + capContent C w (labels C w r) j) → QSeries}
    (hb : ∀ s, capValue Q D r j ν t s = ∑ u, b u * gram C Q D (labels C w r) u s)
    {Φ : Completion col (r ∘ gapSkip j) →ₗ[QSeries] QSeries}
    (hΦ : IsGramFunctional Q D col (r ∘ gapSkip j) t Φ)
    {Ψ : StendhalTriple (labels C w r) (ν + capContent C w (labels C w r) j) →
      Completion col r →ₗ[QSeries] QSeries}
    (hΨ : ∀ u, IsGramFunctional Q D col r u (Ψ u)) :
    Φ ∘ₗ rtMap col (.cap r j h (.nil _)) = ∑ u, b u • Ψ u := by
  refine completion_functional_ext fun μ s => ?_
  show Φ (((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] rtHom col (.cap r j h (.nil _))
    (projectiveVector col r s) : Completion col (r ∘ gapSkip j))) = _
  refine Eq.trans ?_ (LinearMap.sum_apply Finset.univ (fun u => b u • Ψ u) _).symm
  by_cases hμ : μ = ν + capContent C w (labels C w r) j
  · subst hμ
    rw [← hval Φ hΦ s, hb s]
    exact Finset.sum_congr rfl fun u _ => (congrArg (b u * ·) ((hΨ u).same s).symm)
  · rw [hΦ.apply_eq_zero_of_mem_weight hvec (χ := tripleWeight C w r μ)
      (fun e => hμ (eq_of_tripleWeight_eq (hC := hC) r
        (e.trans (tripleWeight_add_capContent r j hw h ν).symm)))
      (rtHom_mem_weight _ (projectiveVector_mem_weight hvec r s))]
    exact (Finset.sum_eq_zero fun u _ =>
      (congrArg (b u * ·) ((hΨ u).other μ hμ s)).trans (mul_zero _)).symm

variable {n' : ℕ} {r' : Fin (n' + 2) → (I → ℕ) × Bool} {j' : Fin (n' + 1)}
  {h' : r' j'.succ = ((r' j'.castSucc).1, !(r' j'.castSucc).2)} {ν' : Multiset I}
  [Module.Finite k (RestrictScalars k
    (TensorProductAlgebra Q (labels C w r') (ν' + capContent C w (labels C w r') j'))
    (capBimodule C Q D w (labels C w r') j' ν').carrier)]
  {t' : StendhalTriple (labels C w (r' ∘ gapSkip j')) ν'}

omit [NeZero D] in
/-- **A map of rows carries the values of a cap**, if it takes pairings to pairings and commutes
with the cap. -/
theorem capValue_eq_of_push (hw : C.IsLongestWord w)
    (hvec : ∀ a, col.signedVec a ∈ (endObj col a).obj.weight (endWeight a (C := C) (w := w)))
    (hval : IsCapValue Q D col r j h ν t)
    {b : StendhalTriple (labels C w r) (ν + capContent C w (labels C w r) j) → QSeries}
    (hb : ∀ s, capValue Q D r j ν t s = ∑ u, b u * gram C Q D (labels C w r) u s)
    {ι : StendhalTriple (labels C w r) (ν + capContent C w (labels C w r) j) →
      StendhalTriple (labels C w r') (ν' + capContent C w (labels C w r') j')}
    (hb' : ∀ s, capValue Q D r' j' ν' t' s =
      ∑ u, b u * gram C Q D (labels C w r') (ι u) s)
    {Φ : Completion col (r ∘ gapSkip j) →ₗ[QSeries] QSeries}
    (hΦ : IsGramFunctional Q D col (r ∘ gapSkip j) t Φ)
    {Ψ : StendhalTriple (labels C w r) (ν + capContent C w (labels C w r) j) →
      Completion col r →ₗ[QSeries] QSeries}
    (hΨ : ∀ u, IsGramFunctional Q D col r u (Ψ u))
    (c : QSeries) (L : Completion col r' →ₗ[QSeries] Completion col r)
    (L' : Completion col (r' ∘ gapSkip j') →ₗ[QSeries] Completion col (r ∘ gapSkip j))
    (hL : rtMap col (.cap r j h (.nil _)) ∘ₗ L = L' ∘ₗ rtMap col (.cap r' j' h' (.nil _)))
    (hι : ∀ u, IsGramFunctional Q D col r' (ι u) (c • (Ψ u ∘ₗ L)))
    (ht : IsGramFunctional Q D col (r' ∘ gapSkip j') t' (c • (Φ ∘ₗ L'))) :
    IsCapValue Q D col r' j' h' ν' t' := by
  intro Φ' hΦ' s
  rw [hΦ'.unique ht, hb' s]
  have key := LinearMap.congr_fun (hval.comp_eq_sum hw hvec hb hΦ hΨ)
    (L ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r' s : Completion col r'))
  replace key := key.trans (LinearMap.sum_apply Finset.univ (fun u => b u • Ψ u) _)
  have hcomm := LinearMap.congr_fun hL
    ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r' s : Completion col r')
  refine Eq.trans (Finset.sum_congr rfl fun u _ => congrArg (b u * ·) ((hι u).same s).symm)
    (Eq.trans ?_ (congrArg (fun y => c * Φ y) hcomm))
  refine Eq.trans ?_ (congrArg (c * ·) key).symm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => mul_left_comm (b u) c _

end Sum

section Black

variable {n : ℕ} {r : Fin (n + 3) → (I → ℕ) × Bool} {j : Fin (n + 2)}
  {h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)}

/-- The cap commutes with the operators `E_i`. -/
theorem rtMap_cap_comp_raiseOne (i : I) :
    rtMap col (.cap r j h (.nil _)) ∘ₗ
        (show Completion col r →ₗ[QSeries] Completion col r from
          (raiseOne (RibbonDiagramB.obj (rowObj col.obj r)).obj i).baseChange QSeries) =
      (show Completion col (r ∘ gapSkip j) →ₗ[QSeries] Completion col (r ∘ gapSkip j) from
          (raiseOne (RibbonDiagramB.obj (rowObj col.obj (r ∘ gapSkip j))).obj i).baseChange
            QSeries) ∘ₗ rtMap col (.cap r j h (.nil _)) := by
  have key : rtHom col (.cap r j h (.nil _)) ∘ₗ
        raiseOne (RibbonDiagramB.obj (rowObj col.obj r)).obj i =
      raiseOne (RibbonDiagramB.obj (rowObj col.obj (r ∘ gapSkip j))).obj i ∘ₗ
        rtHom col (.cap r j h (.nil _)) := LinearMap.ext fun y =>
    letI : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q) :=
      (S.datum.laurentRibbon S.qRoot_eq).braided
    hom_rho_apply ((TensorCat.RibbonStructure.mk (S.datum.laurentRibbon S.qRoot_eq).twist
      (S.datum.laurentRibbon S.qRoot_eq).isRibbon).tangleCalculus.map
        ((Diagram.cap r j h (.nil _)).tangleClass col.obj)) _ y
  exact (LinearMap.baseChange_comp _ _).symm.trans
    ((congrArg (LinearMap.baseChange QSeries) key).trans (LinearMap.baseChange_comp _ _))

omit [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- A pairing with a triple with one strand more, the content written otherwise. -/
theorem IsGramFunctional.outerStrand {m : ℕ} {r : Fin m → (I → ℕ) × Bool} {μ μ' : Multiset I}
    {i : I} {u : StendhalTriple (labels C w r) μ} {Φ : Completion col r →ₗ[QSeries] QSeries}
    (e : μ + {i} = μ') (hΦ : IsGramFunctional Q D col r (u.addStrand i) Φ) :
    IsGramFunctional Q D col r ((FloerLinks.Webster.outerStrand (labels C w r) i e).triple u)
      Φ := by
  subst e
  exact hΦ

/-- **An outer black strand keeps the values of a cap**, if the pairings with triples with one
strand more are multiples, by the weight alone, of the pairings after the operator `E_i`. -/
theorem IsCapValue.addStrand {ν : Multiset I} (x : CapPlace (labels C w r) j ν) (i : I)
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j))
      (capBimodule C Q D w (labels C w r) j ν).carrier)]
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (labels C w r) (ν + {i} + capContent C w (labels C w r) j))
      (capBimodule C Q D w (labels C w r) j (ν + {i})).carrier)]
    (hw : C.IsLongestWord w)
    (hvec : ∀ a, col.signedVec a ∈ (endObj col a).obj.weight (endWeight a (C := C) (w := w)))
    (hcap : HasCapModules C Q D w (labels C w r) j ν)
    (hcap' : HasCapModules C Q D w (labels C w r) j (ν + {i}))
    (hex : ∀ {m : ℕ} (r : Fin (m + 1) → (I → ℕ) × Bool) {μ : Multiset I}
      (s : StendhalTriple (labels C w r) μ), ∃ Φ, IsGramFunctional Q D col r s Φ)
    {c : (I → ℤ) → QSeries}
    (hstep : ∀ {m : ℕ} (r : Fin (m + 1) → (I → ℕ) × Bool) {μ : Multiset I}
      (s : StendhalTriple (labels C w r) μ) {Φ : Completion col r →ₗ[QSeries] QSeries},
      IsGramFunctional Q D col r s Φ → IsGramFunctional Q D col r (s.addStrand i)
        (c (tripleWeight C w r μ) • (Φ ∘ₗ
          (show Completion col r →ₗ[QSeries] Completion col r from
            (raiseOne (RibbonDiagramB.obj (rowObj col.obj r)).obj i).baseChange QSeries))))
    (hup : IsCupValue Q D col r j h ν x.triple)
    (hval : IsCapValue Q D col r j h ν x.triple) :
    IsCapValue Q D col r j h (ν + ({i} : Multiset I)) (x.addStrand i).triple := by
  obtain ⟨b, hb, -⟩ := hup
  obtain ⟨Φ, hΦ⟩ := hex (r ∘ gapSkip j) x.triple
  choose Ψ hΨ using fun u : StendhalTriple (labels C w r)
    (ν + capContent C w (labels C w r) j) => hex r u
  refine capValue_eq_of_push hw hvec hval hb (capValue_addStrand x i hcap hcap' hb) hΦ hΨ
    (c (tripleWeight C w (r ∘ gapSkip j) ν)) _ _ (rtMap_cap_comp_raiseOne i)
    (fun u => ?_) (hstep _ x.triple hΦ)
  rw [← tripleWeight_add_capContent r j hw h ν]
  exact (hstep r u (hΨ u)).outerStrand _

end Black

section Red

variable {n : ℕ} {r : Fin (n + 3) → (I → ℕ) × Bool}
  {h : r (0 : Fin (n + 1)).castSucc.succ =
    ((r (0 : Fin (n + 1)).castSucc.castSucc).1, !(r (0 : Fin (n + 1)).castSucc.castSucc).2)}
  {h' : Fin.init r (0 : Fin (n + 1)).succ =
    ((Fin.init r (0 : Fin (n + 1)).castSucc).1, !(Fin.init r (0 : Fin (n + 1)).castSucc).2)}
  {ν : Multiset I}

/-- **An outer red strand keeps the values of a cap**, if the pairings with triples with one
strand more are the pairings after a map that takes the coefficient of the last end. -/
theorem IsCapValue.addRed (x : CapPlace (labels C w (Fin.init r)) (0 : Fin (n + 1)) ν)
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (labels C w (Fin.init r))
        (ν + capContent C w (labels C w (Fin.init r)) 0))
      (capBimodule C Q D w (labels C w (Fin.init r)) 0 ν).carrier)]
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (labels C w r)
        (ν + capContent C w (labels C w r) (0 : Fin (n + 1)).castSucc))
      (capBimodule C Q D w (labels C w r) (0 : Fin (n + 1)).castSucc ν).carrier)]
    (hw : C.IsLongestWord w)
    (hvec : ∀ a, col.signedVec a ∈ (endObj col a).obj.weight (endWeight a (C := C) (w := w)))
    (hcap : HasCapModules C Q D w (labels C w (Fin.init r)) 0 ν)
    (hcap' : HasCapModules C Q D w (labels C w r) (0 : Fin (n + 1)).castSucc ν)
    (hex : ∀ {m : ℕ} (r : Fin m → (I → ℕ) × Bool) {μ : Multiset I}
      (s : StendhalTriple (labels C w r) μ), ∃ Φ, IsGramFunctional Q D col r s Φ)
    {ε : ∀ a, Module.Dual ℤ[T;T⁻¹] (endObj col a).obj.V}
    (τ : ∀ {m : ℕ} (r : Fin (m + 1) → (I → ℕ) × Bool),
      (RibbonDiagramB.obj (rowObj col.obj r)).obj.V →ₗ[ℤ[T;T⁻¹]]
        (RibbonDiagramB.obj (rowObj col.obj (Fin.init r))).obj.V)
    (hτ : ∀ {m : ℕ} (r : Fin (m + 1) → (I → ℕ) × Bool) (v) (y),
      τ r (rowPush col r (v ⊗ₜ[ℤ[T;T⁻¹]] y)) = ε (r (Fin.last m)) v • y)
    (hstep : ∀ {m : ℕ} (r : Fin (m + 1) → (I → ℕ) × Bool) {μ : Multiset I}
      (s : StendhalTriple (labels C w (Fin.init r)) μ)
      {Φ : Completion col (Fin.init r) →ₗ[QSeries] QSeries},
      IsGramFunctional Q D col (Fin.init r) s Φ →
        IsGramFunctional Q D col r (s.addRed (labels C w r))
          (Φ ∘ₗ (show Completion col r →ₗ[QSeries] Completion col (Fin.init r) from
            (τ r).baseChange QSeries)))
    (hup : IsCupValue Q D col (Fin.init r) 0 h' ν x.triple)
    (hval : IsCapValue Q D col (Fin.init r) 0 h' ν x.triple) :
    IsCapValue Q D col r (0 : Fin (n + 1)).castSucc h ν
      (CapPlace.addRed (labels C w r) x).triple := by
  obtain ⟨b, hb, -⟩ := hup
  obtain ⟨Φ, hΦ⟩ := hex (Fin.init r ∘ gapSkip 0) x.triple
  choose Ψ hΨ using fun u : StendhalTriple (labels C w (Fin.init r))
    (ν + capContent C w (labels C w (Fin.init r)) 0) => hex (Fin.init r) u
  refine capValue_eq_of_push hw hvec hval hb (capValue_addRed x hcap hcap' hb) hΦ hΨ 1
    (show Completion col r →ₗ[QSeries] Completion col (Fin.init r) from
      (τ r).baseChange QSeries)
    (show Completion col (r ∘ gapSkip (0 : Fin (n + 1)).castSucc) →ₗ[QSeries]
        Completion col (Fin.init r ∘ gapSkip 0) from
      (τ (r ∘ gapSkip (0 : Fin (n + 1)).castSucc)).baseChange QSeries)
    ?_ (fun u => ?_) ?_
  · have key : rtHom col (.cap (Fin.init r) 0 h' (.nil _)) ∘ₗ τ r =
        τ (r ∘ gapSkip (0 : Fin (n + 1)).castSucc) ∘ₗ
          rtHom col (.cap r (0 : Fin (n + 1)).castSucc h (.nil _)) := by
      refine LinearMap.ext fun z => ?_
      obtain ⟨p, rfl⟩ : ∃ p, rowPush col r p = z := by
        obtain ⟨p, hp⟩ := rowTensor_surjective [signed col.obj (r (Fin.last (n + 2)))]
          (rowList col.obj (Fin.init r)) (rowCast (cons_rowList_init col r).symm z)
        exact ⟨p, (congrArg (rowCast (cons_rowList_init col r)) hp).trans (rowCast_rowCast _ _ _)⟩
      refine DFunLike.congr_fun
        (f := (rtHom col (.cap (Fin.init r) 0 h' (.nil _)) ∘ₗ τ r) ∘ₗ rowPush col r)
        (g := (τ (r ∘ gapSkip (0 : Fin (n + 1)).castSucc) ∘ₗ
          rtHom col (.cap r (0 : Fin (n + 1)).castSucc h (.nil _))) ∘ₗ rowPush col r)
        (TensorProduct.ext' fun v y => ?_) p
      refine (congrArg (rtHom col (.cap (Fin.init r) 0 h' (.nil _))) (hτ r v y)).trans ?_
      refine (map_smul _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg (τ (r ∘ gapSkip (0 : Fin (n + 1)).castSucc))
        (rtHom_cap_rowPush col r _ h rfl 0 h' rfl v y).symm)
      exact (hτ (r ∘ gapSkip (0 : Fin (n + 1)).castSucc) v _).symm
    exact (LinearMap.baseChange_comp _ _).symm.trans
      ((congrArg (LinearMap.baseChange QSeries) key).trans (LinearMap.baseChange_comp _ _))
  · rw [one_smul]
    exact hstep r u (hΨ u)
  · rw [one_smul]
    exact hstep (r ∘ gapSkip (0 : Fin (n + 1)).castSucc) x.triple hΦ

end Red

end FloerLinks.Webster
