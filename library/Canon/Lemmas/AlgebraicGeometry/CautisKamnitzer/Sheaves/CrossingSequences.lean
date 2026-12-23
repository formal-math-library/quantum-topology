/-
The two short exact sequences of a crossing.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingBases
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.StructureSheaf
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientHom

/-!
# The two short exact sequences of a crossing

With `V` the component of the crossing `Z` over the correspondence of the cap and `Q = O_V ⊗ E^∨ ⊗
E'`, the trace maps `Q` onto the kernel of `O_Z → O_Δ`, and `q (c ⊗ e')` maps the structure sheaf
of the diagonal, twisted by the weight `-d` of `z`, onto the kernel of `O_Z ⊗ E^∨ ⊗ E' → Q`.
These are the standard sequences in the proofs of the theorem on twists and of the second
Reidemeister move of Cautis and Kamnitzer.

## Main definitions and results

* `CautisKamnitzer.capComponentSheaf`: the sheaf `Q`.
* `CautisKamnitzer.shortExact_crossingSheaf`, `CautisKamnitzer.shortExact_twistedCrossingSheaf`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram Subquotient Matrix

namespace CautisKamnitzer

open Chain

/-- A homogeneous multiple has a homogeneous cofactor modulo an ideal with homogeneous components. -/
theorem exists_homogeneous_factor {P : Type} [Preorder P] {X : GradedRingDiagram P} {U : P}
    {I : Ideal (X.ring U)} (hI : ∀ x ∈ I, ∀ k, (X.coaction U x).coeff k ∈ I) {f x y : X.ring U}
    {j k : ℤ} (hf : f ∈ X.piece U j) (hx : x ∈ X.piece U k) (h : x - y * f ∈ I) :
    ∃ y' ∈ X.piece U (k - j), x - y' * f ∈ I := by
  refine ⟨_, LaurentCoaction.coeff_mem_piece (X.isCoaction U) y (k - j), ?_⟩
  convert hI _ h k using 1
  rw [map_sub (X.coaction U), AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, (LaurentCoaction.mem_piece _).1 hx,
    LaurentCoaction.coeff_C_mul_T, if_pos rfl, mul_comm y f, coeff_coaction_mul hf]
  exact congrArg _ (mul_comm _ _)

variable {N n : ℕ} (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The data of `O_Z`. -/
abbrev crossingData : (crossingProduct hn d w).Subquotient PUnit :=
  restrictToLocus d w hn hn (fun _ _ L L' => InCrossingLocus i L L') (Subquotient.unit _)

/-- The data of `O_Δ`. -/
abbrev diagonalData : (crossingProduct hn d w).Subquotient PUnit :=
  restrictToLocus d w hn hn (fun _ _ M M' => M = M') (Subquotient.unit _)

/-- The data of `O_Z ⊗ E^∨ ⊗ E'`. -/
abbrev twistedCrossingData : (crossingProduct hn d w).Subquotient
    ((Fin 2 × Fin N) × Fin 2 × Fin N) :=
  restrictToLocus d w hn hn (fun _ _ L L' => InCrossingLocus i L L') (twistData hn d w i)

/-- The data of `O_V ⊗ E^∨ ⊗ E'`. -/
abbrev capComponentData : (crossingProduct hn d w).Subquotient
    ((Fin 2 × Fin N) × Fin 2 × Fin N) :=
  restrictToLocus d w hn hn (capCrossRel N (n + 2) i) (twistData hn d w i)

/-- The sheaf `Q = O_V ⊗ E^∨ ⊗ E'` on the component of a crossing over the correspondence of the
cap. -/
abbrev capComponentSheaf : (crossingProduct hn d w).Modules :=
  (capComponentData hn d w i).toModule

/-- The crossing locus is kept by base change and scaling, so its ideal by weight components. -/
theorem component_mem_crossingIdeal {U : ChartSet (n + 2) × ChartSet (n + 2)}
    {x : (crossingProduct hn d w).ring U} (hx : x ∈ crossingIdeal hn d w i U) (k : ℤ) :
    ((crossingProduct hn d w).coaction U x).coeff k ∈
      crossingIdeal hn d w i U :=
  component_mem_locusIdeal d w (Rel := fun _ _ L L' => InCrossingLocus i L L')
    (fun _ _ _ _ f _ _ h => CrossRel.map h f)
    (fun _ _ _ _ hu _ _ h => fun k hk hk' => by rw [member_scale, member_scale, h k hk hk']) hx k

namespace IsCrossingBasis

variable {U : ChartSet (n + 2) × ChartSet (n + 2)} {c e : Fin 2 × Fin N → chartOverlap hn U.1}
  {c' e' : Fin 2 × Fin N → chartOverlap hn U.2} {η η' : ℤ}
  (h : IsCrossingBasis hn d w i U c e c' e' η η')
include h

/-- The sections of `O_Z ⊗ E^∨ ⊗ E'` set to zero. -/
theorem mem_den_twistedCrossingData_iff
    {v : (Fin 2 × Fin N) × Fin 2 × Fin N → (crossingProduct hn d w).ring U}
    (hv : v ∈ (twistData hn d w i).num U) :
    v ∈ (twistedCrossingData hn d w i).den U ↔
      crossingGen hn d w U e c' ⬝ᵥ v ∈ crossingIdeal hn d w i U :=
  h.isTrivialisedBy.mem_den_restrictTo_iff hv

/-- The sections of `Q` set to zero. -/
theorem mem_den_capComponentData_iff
    {v : (Fin 2 × Fin N) × Fin 2 × Fin N → (crossingProduct hn d w).ring U}
    (hv : v ∈ (twistData hn d w i).num U) :
    v ∈ (capComponentData hn d w i).den U ↔
      crossingGen hn d w U e c' ⬝ᵥ v ∈ capComponentIdeal hn d w i U :=
  h.isTrivialisedBy.mem_den_restrictTo_iff hv

end IsCrossingBasis

/-- The diagonal lies in the locus of the crossing. -/
theorem crossingIdeal_le_diagonalIdeal (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    crossingIdeal hn d w i U ≤ diagonalIdeal hn d w U := fun _ hx A _ _ φ hφ =>
  hx A φ fun k _ _ => congrArg (fun M => M.member k) hφ

/-- The sections of `O_Z` set to zero. -/
theorem mem_den_crossingData_iff {U : ChartSet (n + 2) × ChartSet (n + 2)}
    (v : PUnit → (crossingProduct hn d w).ring U) :
    v ∈ (crossingData hn d w i).den U ↔ v PUnit.unit ∈ crossingIdeal hn d w i U :=
  mem_den_iff (X := crossingProduct hn d w)
    (hI := fun h x hx => res_mem_locusIdeal hn hn (fun _ _ L L' => InCrossingLocus i L L') h x hx) v

/-- The sections of `O_Δ` set to zero. -/
theorem mem_den_diagonalData_iff {U : ChartSet (n + 2) × ChartSet (n + 2)}
    (v : PUnit → (crossingProduct hn d w).ring U) :
    v ∈ (diagonalData hn d w).den U ↔ v PUnit.unit ∈ diagonalIdeal hn d w U :=
  mem_den_iff (X := crossingProduct hn d w)
    (hI := fun h x hx => res_mem_locusIdeal hn hn (fun _ _ M M' => M = M') h x hx) v

/-- Restriction of functions of the first factor. -/
theorem res_leftFun {U V : ChartSet (n + 2) × ChartSet (n + 2)} (h : U ≤ V)
    (f : chartOverlap hn U.1) : (crossingProduct hn d w).res h (leftFun hn d w U f) =
      leftFun hn d w V (chartRes hn h.1 f) :=
  (GradedRingDiagram.Map.fst (chartDiagram hn d w) (chartDiagram hn d w)).natural (U := U) (V := V)
    h f

/-- Restriction of functions of the second factor. -/
theorem res_rightFun {U V : ChartSet (n + 2) × ChartSet (n + 2)} (h : U ≤ V)
    (f : chartOverlap hn U.2) : (crossingProduct hn d w).res h (rightFun hn d w U f) =
      rightFun hn d w V (chartRes hn h.2 f) :=
  (GradedRingDiagram.Map.snd (chartDiagram hn d w) (chartDiagram hn d w)).natural (U := U) (V := V)
    h f

/-- The generator on a smaller open. -/
theorem res_crossingGen {U V : ChartSet (n + 2) × ChartSet (n + 2)} (h : U ≤ V)
    (c : Fin 2 × Fin N → chartOverlap hn U.1) (e' : Fin 2 × Fin N → chartOverlap hn U.2) :
    (crossingProduct hn d w).res h ∘ crossingGen hn d w U c e' =
      crossingGen hn d w V (chartRes hn h.1 ∘ c) (chartRes hn h.2 ∘ e') :=
  funext fun _ => (map_mul ((crossingProduct hn d w).res h) _ _).trans
    (congrArg₂ (· * ·) (res_leftFun hn d w h _) (res_rightFun hn d w h _))

/-- The factor `q` on a smaller open. -/
theorem res_capFactor {U V : ChartSet (n + 2) × ChartSet (n + 2)} (h : U ≤ V)
    (c' : Fin 2 × Fin N → chartOverlap hn U.2) (e : Fin 2 × Fin N → chartOverlap hn U.1) :
    (crossingProduct hn d w).res h (capFactor hn d w U c' e) =
      capFactor hn d w V (chartRes hn h.2 ∘ c') (chartRes hn h.1 ∘ e) := by
  refine (((crossingProduct hn d w).res h).toRingHom.map_dotProduct _ _).trans ?_
  rw [shift_comp ((crossingProduct hn d w).res h).toRingHom]
  exact congrArg₂ dotProduct (funext fun _ => res_rightFun hn d w h _)
    (congrArg _ (funext fun _ => res_leftFun hn d w h _))

/-- The trace `Q → O_Z`. -/
def traceLinearHom : (capComponentData hn d w i).LinearHom (crossingData hn d w i) 0 where
  lin U := LinearMap.pi fun _ => diagSum ((crossingProduct hn d w).ring U)
  mem_num _ _ _ := Submodule.mem_top
  mem_den U v hv hd := by
    obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i U
    refine (mem_den_crossingData_iff hn d w i _).2 ?_
    show diagSum _ v ∈ crossingIdeal hn d w i U
    rw [← sub_add_cancel (diagSum _ v) ((crossingGen hn d w U e c' ⬝ᵥ v) * diagonalFactor hn d w U c e')]
    exact add_mem (h.diagSum_sub_mem hn d w i hv) ((h.isCrossingIdeals hn d w i).mul_diagonalFactor_mem_iff.2
      ((h.mem_den_capComponentData_iff hn d w i hv).1 hd))
  piece U v k _ hv _ := by
    show diagSum _ v ∈ _
    rw [diagSum_apply, add_zero, show k - (crossingData hn d w i).exp PUnit.unit = k from sub_zero k]
    refine sum_mem fun p _ => ?_
    have := hv (p, p)
    rwa [show (capComponentData hn d w i).exp (p, p) = 0 from neg_add_cancel _, sub_zero] at this
  natural {U V} h v _ := by
    convert Submodule.zero_mem ((crossingData hn d w i).den V) using 1
    refine sub_eq_zero.2 (funext fun _ => ?_)
    show (crossingProduct hn d w).res h (diagSum _ v) = diagSum _ _
    rw [diagSum_apply, diagSum_apply, map_sum]
    rfl

/-- The restriction `O_Z → O_Δ`. -/
def crossingToDiagonal : (crossingData hn d w i).LinearHom (diagonalData hn d w) 0 where
  lin _ := LinearMap.id
  mem_num _ _ _ := Submodule.mem_top
  mem_den U v _ hd := (mem_den_diagonalData_iff hn d w v).2
    (crossingIdeal_le_diagonalIdeal hn d w i U ((mem_den_crossingData_iff hn d w i v).1 hd))
  piece U v k _ hv j := by rw [add_zero]; exact hv j
  natural {U V} h v _ := by
    convert Submodule.zero_mem ((diagonalData hn d w).den V) using 1
    exact sub_self _

/-- **The sequence `0 → Q → O_Z → O_Δ → 0`.** -/
theorem shortExact_crossingSheaf :
    ∃ (f : capComponentSheaf hn d w i ⟶ crossingSheaf d w hn i)
      (g : crossingSheaf d w hn i ⟶ diagonalSheaf hn d w) (h : f ≫ g = 0),
      (ShortComplex.mk f g h).ShortExact := by
  let f := (traceLinearHom hn d w i).toHom
  let g := (crossingToDiagonal hn d w i).toHom
  have hfg : f ≫ g = 0 := by
    ext A y
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i A.pos
    refine ((crossingToDiagonal hn d w i).toHom_eq_zero_iff _).2 ((mem_den_diagonalData_iff hn d w _).2 ?_)
    show diagSum _ v ∈ diagonalIdeal hn d w A.pos
    exact (h.isCrossingIdeals hn d w i).mem_diag_iff.2 ⟨_, h.diagSum_sub_mem hn d w i hv.1⟩
  refine ⟨f, g, hfg, shortExact_of_forall _ (fun A => ?_) (fun A x hx => ?_) fun A y => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i A.pos
    have hv0 : diagSum _ v ∈ crossingIdeal hn d w i A.pos :=
      (mem_den_crossingData_iff hn d w i _).1 (((traceLinearHom hn d w i).toHom_eq_zero_iff _).1 hy)
    refine (Submodule.Quotient.mk_eq_zero _).2 ((h.mem_den_capComponentData_iff hn d w i hv.1).2 ?_)
    refine (h.isCrossingIdeals hn d w i).mul_diagonalFactor_mem_iff.1 ?_
    exact (sub_sub_cancel (diagSum _ v) _ ▸ sub_mem hv0 (h.diagSum_sub_mem hn d w i hv.1) : _)
  · obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i A.pos
    have hv0 : v PUnit.unit ∈ diagonalIdeal hn d w A.pos :=
      (mem_den_diagonalData_iff hn d w _).1 (((crossingToDiagonal hn d w i).toHom_eq_zero_iff _).1 hx)
    obtain ⟨y, hy⟩ := (h.isCrossingIdeals hn d w i).mem_diag_iff.1 hv0
    have hvk := hv.2 PUnit.unit
    rw [show A.wt - (crossingData hn d w i).exp PUnit.unit = A.wt from sub_zero _] at hvk
    obtain ⟨y', hy', hxy⟩ := exists_homogeneous_factor
      (X := crossingProduct hn d w)
      (fun x hx k => component_mem_crossingIdeal hn d w i hx k)
      h.diagonalFactor_mem_piece hvk hy
    refine ⟨Submodule.Quotient.mk ⟨_, Subquotient.mem_weightPart_restrictTo (twistData hn d w i)
        (I := capComponentIdeal hn d w i) (fun h x hx => res_mem_locusIdeal hn hn _ h x hx)
        (A := A) (h.isTrivialisedBy.smul_mem_weightPart hy')⟩,
      (Submodule.Quotient.eq _).2 ((mem_den_crossingData_iff hn d w i _).2 ?_)⟩
    show diagSum _ (y' • crossingGen hn d w A.pos c e') - v PUnit.unit ∈ crossingIdeal hn d w i A.pos
    rw [map_smul, diagSum_apply, smul_eq_mul, ← neg_sub]
    exact neg_mem hxy
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk ⟨v.1, Submodule.mem_top, v.2.2⟩, rfl⟩

/-- The first basis on an open. -/
def basisAt (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    {b : (Fin 2 × Fin N → chartOverlap hn U.1) × (Fin 2 × Fin N → chartOverlap hn U.1) ×
        (Fin 2 × Fin N → chartOverlap hn U.2) × (Fin 2 × Fin N → chartOverlap hn U.2) × ℤ × ℤ //
      IsCrossingBasis hn d w i U b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2} :=
  Classical.choice <| by
    obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i U
    exact ⟨⟨(c, e, c', e', η, η'), h⟩⟩

/-- The section `q (c ⊗ e')` on an open. -/
def capSection (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    (Fin 2 × Fin N) × Fin 2 × Fin N → (crossingProduct hn d w).ring U :=
  capFactor hn d w U (basisAt hn d w i U).1.2.2.1 (basisAt hn d w i U).1.2.1 •
    crossingGen hn d w U (basisAt hn d w i U).1.1 (basisAt hn d w i U).1.2.2.2.1

/-- The value of a form on the section is the factor of its bases. -/
theorem dot_capSection_sub_mem {U : ChartSet (n + 2) × ChartSet (n + 2)}
    {c e : Fin 2 × Fin N → chartOverlap hn U.1} {c' e' : Fin 2 × Fin N → chartOverlap hn U.2}
    {η η' : ℤ} (h : IsCrossingBasis hn d w i U c e c' e' η η') :
    crossingGen hn d w U e c' ⬝ᵥ capSection hn d w i U - capFactor hn d w U c' e ∈ crossingIdeal hn d w i U :=
  h.dot_capFactor_sub_mem hn d w i (basisAt hn d w i U).2

/-- The section on a smaller open. -/
theorem res_capSection {U V : ChartSet (n + 2) × ChartSet (n + 2)} (hUV : U ≤ V) :
    (crossingProduct hn d w).res hUV ∘ capSection hn d w i U -
      capSection hn d w i V ∈ (twistedCrossingData hn d w i).den V := by
  set b := (basisAt hn d w i U).1
  have h : IsCrossingBasis hn d w i U b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2 :=
    (basisAt hn d w i U).2
  let ρ := (crossingProduct hn d w).res hUV
  have hV := h.res hn d w i hUV
  have hgen := res_crossingGen hn d w hUV b.2.1 b.2.2.1
  have hq := res_capFactor hn d w hUV b.2.2.1 b.2.1
  have hmem : ρ ∘ capSection hn d w i U ∈ (twistData hn d w i).num V :=
    (twistData hn d w i).res_num hUV _ (Submodule.smul_mem _ _ h.isTrivialisedBy.mem_num)
  refine (hV.mem_den_twistedCrossingData_iff hn d w i (sub_mem hmem
    (Submodule.smul_mem _ _ (basisAt hn d w i V).2.isTrivialisedBy.mem_num))).2 ?_
  have h2 : ρ (crossingGen hn d w U b.2.1 b.2.2.1 ⬝ᵥ capSection hn d w i U -
      capFactor hn d w U b.2.2.1 b.2.1) ∈ crossingIdeal hn d w i V :=
    res_mem_locusIdeal hn hn (fun _ _ L L' => InCrossingLocus i L L') hUV _
      (dot_capSection_sub_mem hn d w i h)
  have hdot : ρ (crossingGen hn d w U b.2.1 b.2.2.1 ⬝ᵥ capSection hn d w i U) =
      crossingGen hn d w V (chartRes hn hUV.1 ∘ b.2.1) (chartRes hn hUV.2 ∘ b.2.2.1) ⬝ᵥ
        (ρ ∘ capSection hn d w i U) :=
    (ρ.toRingHom.map_dotProduct _ _).trans (congrArg (· ⬝ᵥ _) hgen)
  rw [map_sub, show ρ (capFactor hn d w U b.2.2.1 b.2.1) = _ from hq, hdot] at h2
  rw [dotProduct_sub]
  convert sub_mem h2 (dot_capSection_sub_mem hn d w i hV) using 1
  exact (sub_sub_sub_cancel_right _ _ _).symm

/-- The section as a map `O_Δ → O_Z ⊗ E^∨ ⊗ E'` raising weights by `-d`. -/
def sectionLinearHom :
    (diagonalData hn d w).LinearHom (twistedCrossingData hn d w i) (-d) where
  lin U := (LinearMap.proj PUnit.unit).smulRight (capSection hn d w i U)
  mem_num U v _ := Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (basisAt hn d w i U).2.isTrivialisedBy.mem_num)
  mem_den U v _ hd := by
    have h := (basisAt hn d w i U).2
    refine (h.mem_den_twistedCrossingData_iff hn d w i
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h.isTrivialisedBy.mem_num))).2 ?_
    show _ ⬝ᵥ (v PUnit.unit • capSection hn d w i U) ∈ crossingIdeal hn d w i U
    rw [dotProduct_smul, smul_eq_mul,
      show crossingGen hn d w U _ _ ⬝ᵥ capSection hn d w i U = _ from
        (dotProduct_smul _ _ _).trans ((congrArg _ h.isTrivialisedBy.dot_eq_one).trans (mul_one _))]
    exact (h.isCrossingIdeals hn d w i).mul_capFactor_mem_iff.2 ((mem_den_diagonalData_iff hn d w v).1 hd)
  piece U v k _ hv p := by
    have h := (basisAt hn d w i U).2
    have := hv PUnit.unit
    rw [show k - (diagonalData hn d w).exp PUnit.unit = k from sub_zero _] at this
    show v PUnit.unit * (capFactor hn d w U _ _ * crossingGen hn d w U _ _ p) ∈ _
    obtain ⟨⟨c, e, c', e', η, η'⟩, h⟩ := basisAt hn d w i U
    have h1 := mul_mem_piece (X := crossingProduct hn d w) this
      (mul_mem_piece (X := crossingProduct hn d w) h.capFactor_mem_piece
        (h.isTrivialisedBy.isHomogeneous p))
    convert h1 using 2
    show k + -d - (twistData hn d w i).exp p = _
    ring
  natural {U V} h v _ := by
    have := Submodule.smul_mem _ ((crossingProduct hn d w).res h (v PUnit.unit))
      (res_capSection hn d w i h)
    convert this using 1
    rw [smul_sub]
    refine congrArg (· - _) (funext fun p => ?_)
    exact map_mul _ _ _

/-- The projection `O_Z ⊗ E^∨ ⊗ E' → Q`. -/
def twistedToCapComponent :
    (twistedCrossingData hn d w i).LinearHom (capComponentData hn d w i) 0 where
  lin _ := LinearMap.id
  mem_num _ _ hv := hv
  mem_den U v hv hd := by
    obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i U
    exact (h.mem_den_capComponentData_iff hn d w i hv).2 fun A _ _ φ hφ =>
      (h.mem_den_twistedCrossingData_iff hn d w i hv).1 hd A φ hφ.1
  piece U v k _ hv j := by rw [add_zero]; exact hv j
  natural {U V} h v _ := by
    convert Submodule.zero_mem ((capComponentData hn d w i).den V) using 1
    exact sub_self _

/-- The section `q (c ⊗ e')` is zero on the component over the correspondence of the cap. -/
theorem sectionLinearHom_comp_twistedToCapComponent :
    (sectionLinearHom hn d w i).toHomTwist ≫ (twistedToCapComponent hn d w i).toHom = 0 := by
  ext A y
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i A.pos
  refine ((twistedToCapComponent hn d w i).toHom_eq_zero_iff _).2 ?_
  refine (h.mem_den_capComponentData_iff hn d w i (Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (basisAt hn d w i A.pos).2.isTrivialisedBy.mem_num))).2
      ((h.isCrossingIdeals hn d w i).mem_cap_iff.2 ⟨v PUnit.unit, ?_⟩)
  let r : (crossingProduct hn d w).ring A.pos := v PUnit.unit
  show crossingGen hn d w A.pos e c' ⬝ᵥ (r • capSection hn d w i A.pos) -
    r * capFactor hn d w A.pos c' e ∈ crossingIdeal hn d w i A.pos
  rw [dotProduct_smul, smul_eq_mul, ← mul_sub]
  exact Ideal.mul_mem_left _ _ (dot_capSection_sub_mem hn d w i h)

/-- **The sequence `0 → O_Δ{-d} → O_Z ⊗ E^∨ ⊗ E' → Q → 0`.** -/
theorem shortExact_twistedCrossingSheaf :
    (ShortComplex.mk _ _ (sectionLinearHom_comp_twistedToCapComponent hn d w i)).ShortExact := by
  have hval : ∀ {U : ChartSet (n + 2) × ChartSet (n + 2)}
      {c e : Fin 2 × Fin N → chartOverlap hn U.1} {c' e' : Fin 2 × Fin N → chartOverlap hn U.2}
      {η η' : ℤ} (_ : IsCrossingBasis hn d w i U c e c' e' η η')
      (r : (crossingProduct hn d w).ring U),
      crossingGen hn d w U e c' ⬝ᵥ (r • capSection hn d w i U) - r * capFactor hn d w U c' e ∈
        crossingIdeal hn d w i U := fun h r => by
    rw [dotProduct_smul, smul_eq_mul, ← mul_sub]
    exact Ideal.mul_mem_left _ r (dot_capSection_sub_mem hn d w i h)
  have hnum : ∀ (U : ChartSet (n + 2) × ChartSet (n + 2))
      (r : (crossingProduct hn d w).ring U),
      r • capSection hn d w i U ∈ (twistData hn d w i).num U := fun U r =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (basisAt hn d w i U).2.isTrivialisedBy.mem_num)
  refine shortExact_of_forall _ (fun A => ?_) (fun A x hx => ?_) fun A y => ?_
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i A.pos
    let r : (crossingProduct hn d w).ring A.pos := v PUnit.unit
    have h0 : crossingGen hn d w A.pos e c' ⬝ᵥ (r • capSection hn d w i A.pos) ∈
        crossingIdeal hn d w i A.pos :=
      (h.mem_den_twistedCrossingData_iff hn d w i (hnum _ _)).1
        (((sectionLinearHom hn d w i).toHomTwist_eq_zero_iff _).1 hy)
    have h1 : r * capFactor hn d w A.pos c' e ∈ crossingIdeal hn d w i A.pos := by
      have h2 := sub_mem h0 (hval h r)
      rwa [sub_sub_cancel] at h2
    exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_den_diagonalData_iff hn d w _).2
      ((h.isCrossingIdeals hn d w i).mul_capFactor_mem_iff.1 h1))
  · obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i A.pos
    have hv0 := (h.mem_den_capComponentData_iff hn d w i hv.1).1
      (((twistedToCapComponent hn d w i).toHom_eq_zero_iff _).1 hx)
    obtain ⟨y, hy⟩ := (h.isCrossingIdeals hn d w i).mem_cap_iff.1 hv0
    obtain ⟨y', hy', hxy⟩ := exists_homogeneous_factor
      (X := crossingProduct hn d w)
      (fun x hx k => component_mem_crossingIdeal hn d w i hx k)
      h.capFactor_mem_piece (h.isTrivialisedBy.dot_mem_piece hv.2) hy
    rw [show A.wt - (-η + η') - (η - d - η') = A.wt - -d by ring] at hy'
    refine ⟨Submodule.Quotient.mk ⟨fun _ => y', Submodule.mem_top, fun _ => ?_⟩,
      (Submodule.Quotient.eq _).2 ?_⟩
    · rw [show ((GradedRingDiagram.Site.shiftWeight (-d)).obj A).wt -
          (diagonalData hn d w).exp PUnit.unit = A.wt - -d from sub_zero _]
      exact hy'
    · refine (h.mem_den_twistedCrossingData_iff hn d w i (sub_mem (hnum _ _) hv.1)).2 ?_
      show _ ⬝ᵥ (y' • capSection hn d w i A.pos - v) ∈ crossingIdeal hn d w i A.pos
      rw [dotProduct_sub]
      convert sub_mem (hval h y') hxy using 1
      ring
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk ⟨v.1, v.2.1, v.2.2⟩, rfl⟩

end CautisKamnitzer

end
