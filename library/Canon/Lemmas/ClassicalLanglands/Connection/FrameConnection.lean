import Canon.ClassicalLanglands.ConnectionAlong
import Canon.ClassicalLanglands.TensorConnection
import Canon.Lemmas.ClassicalLanglands.Connection.InvariantFrame

/-!
# Connections along a group and derivatives along its lifted frame

For an invariant frame of a group scheme `A`, a connection along `A` on a module on `A × T` gives
a derivative of the module along each lifted field of the frame, and is determined by them. When
`A` is commutative these derivatives commute, and conversely commuting derivatives along the
lifted fields come from exactly one connection.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsDerivativeAlong.of_leibniz_generators`: the Leibniz rule
  holds for all functions once it holds for generators of the functions on affine opens.
* `ClassicalLanglands.InvariantFrame.isDerivativeAlong_frameAct`,
  `ClassicalLanglands.InvariantFrame.frameAct_comm`,
  `ClassicalLanglands.InvariantFrame.eq_of_frameAct_eq`,
  `ClassicalLanglands.InvariantFrame.existsUnique_connection`: the correspondence.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {M : X.Modules} {D : ∀ W : X.Opens, Γ(X, W) →+ Γ(X, W)}
  {a : ∀ W : X.Opens, Γ(M, W) →+ Γ(M, W)}

/-- A natural operator on the sections of a module obeying the Leibniz rule for generators of the
functions on affine opens covering the scheme is a derivative. -/
theorem IsDerivativeAlong.of_leibniz_generators (hD : IsSheafDerivation D)
    (hres : ∀ {W W' : X.Opens} (h : W' ≤ W) (s : Γ(M, W)), M.res h (a W s) = a W' (M.res h s))
    (hgen : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ∃ S : Set Γ(X, V),
      Subring.closure S = ⊤ ∧ ∀ r ∈ S, ∀ (W : X.Opens) (h : W ≤ V) (s : Γ(M, W)),
        a W (X.presheaf.map (homOfLE h).op r • s) =
          D W (X.presheaf.map (homOfLE h).op r) • s + X.presheaf.map (homOfLE h).op r • a W s) :
    IsDerivativeAlong D M a := by
  refine ⟨hres, fun W r s => ?_⟩
  have hloc : ∀ x ∈ W, ∃ (B : X.Opens) (hB : B ≤ W), x ∈ B ∧
      M.res hB (a W (r • s)) = M.res hB (D W r • s + r • a W s) := by
    intro x hxW
    obtain ⟨V, hV, hxV, S, hS, hS₀⟩ := hgen x
    obtain ⟨f, hfW, hxf⟩ := hV.exists_basicOpen_le ⟨x, hxW⟩ hxV
    let ρ : Γ(X, V) →+* Γ(X, X.basicOpen f) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
    have h1 : ∀ V : X.Opens, D V 1 = 0 := fun V => by simpa using hD.leibniz V 1 1
    let R : Subring Γ(X, X.basicOpen f) :=
      { carrier := {c | ∀ t : Γ(M, X.basicOpen f),
          a _ (c • t) = D _ c • t + c • a _ t}
        one_mem' := fun t => by simp [h1]
        zero_mem' := fun t => by simp
        add_mem' := fun {b c} hb hc t => by
          rw [_root_.add_smul, map_add, hb t, hc t, map_add, _root_.add_smul, _root_.add_smul]
          abel
        neg_mem' := fun {b} hb t => by
          rw [neg_smul, map_neg, hb t, map_neg, neg_smul, neg_smul]
          abel
        mul_mem' := fun {b c} hb hc t => by
          rw [mul_smul, hb, hc, hD.leibniz, smul_add, smul_smul, smul_smul, smul_smul,
            _root_.add_smul,
            mul_comm c (D _ b)]
          abel }
    have hρ : ∀ c, ρ c ∈ R := fun c => by
      have hle : Subring.closure S ≤ R.comap ρ :=
        Subring.closure_le.2 fun g hg => hS₀ g hg _ (X.basicOpen_le f)
      exact hle (hS ▸ Subring.mem_top c)
    let := ρ.toAlgebra
    have : IsLocalization.Away f Γ(X, X.basicOpen f) := hV.isLocalization_basicOpen f
    refine ⟨X.basicOpen f, hfW, hxf, ?_⟩
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hp⟩ :=
      IsLocalization.surj (Submonoid.powers f) (X.presheaf.map (homOfLE hfW).op r)
    have hunit : IsUnit (ρ (f ^ n)) := IsLocalization.map_units Γ(X, X.basicOpen f)
      (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
    have key : ∀ (c u : Γ(X, X.basicOpen f)), IsUnit u → u ∈ R → c * u ∈ R →
        ∀ t : Γ(M, X.basicOpen f), a _ (c • t) = D _ c • t + c • a _ t := fun c u hu huR hcu t => by
      refine hu.smul_left_cancel.1 ?_
      have e := huR (c • t)
      rw [smul_smul, mul_comm u c, hcu t, hD.leibniz, _root_.add_smul] at e
      rw [smul_add, smul_smul, smul_smul]
      have e' : u • a _ (c • t) =
          (c * D _ u) • t + (u * D _ c) • t + (c * u) • a _ t - (D _ u * c) • t := by
        rw [e, smul_smul]; abel
      rw [e', mul_comm (D _ u) c, mul_comm c u]
      abel
    rw [hres, res_add, res_smul, res_smul, res_smul, hD.res, hres]
    exact key _ _ hunit (hρ _)
      ((show X.presheaf.map (homOfLE hfW).op r * ρ (f ^ n) = ρ p from hp) ▸ hρ p) _
  choose B hB hxB hBeq using hloc
  exact eq_of_forall_res_eq (fun x : W => B x.1 x.2) (fun x => hB x.1 x.2)
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxB x hx⟩) fun x => hBeq x.1 x.2

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The commutator of two combinations of commuting operators which obey a Leibniz rule on the
coefficients. -/
theorem sum_smul_sub_sum_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (a : Fin n → M →+ M) (s : M) (c d : Fin n → R) (Dd Dc : Fin n → Fin n → R)
    (hd : ∀ i j t, a i (d j • t) = Dd i j • t + d j • a i t)
    (hc : ∀ i j t, a i (c j • t) = Dc i j • t + c j • a i t)
    (hcomm : ∀ i j, a i (a j s) = a j (a i s)) :
    ∑ i, c i • a i (∑ j, d j • a j s) - ∑ i, d i • a i (∑ j, c j • a j s) =
      ∑ j, ((∑ i, c i * Dd i j) - ∑ i, d i * Dc i j) • a j s := by
  have key : ∀ (c d : Fin n → R) (Dd : Fin n → Fin n → R),
      (∀ i j t, a i (d j • t) = Dd i j • t + d j • a i t) →
      ∑ i, c i • a i (∑ j, d j • a j s) =
        ∑ j, (∑ i, c i * Dd i j) • a j s + ∑ i, ∑ j, (c i * d j) • a i (a j s) :=
    fun c d Dd hd => by
      simp only [map_sum, hd, Finset.smul_sum, smul_add, smul_smul, Finset.sum_add_distrib,
        Finset.sum_smul]
      rw [Finset.sum_comm]
  rw [key c d Dd hd, key d c Dc hc]
  conv_lhs => arg 2; arg 2; rw [Finset.sum_comm]
  simp only [sub_smul, Finset.sum_sub_distrib]
  simp only [fun i j => show (d j * c i) • a j (a i s) = (c i * d j) • a i (a j s) by
    rw [mul_comm, hcomm]]
  abel

namespace InvariantFrame

variable (F : InvariantFrame A) {T : Over (Spec (CommRingCat.of k))} {N : (A ⊗ T).left.Modules}

/-- The operator on the sections of a connection given by a field of the frame. -/
def frameAct (C : ConnectionAlong (fst A T) (snd A T) N) (i : Fin F.rank)
    (W : (A ⊗ T).left.Opens) : Γ(N, W) →+ Γ(N, W) :=
  C.act (U := ⊤) (show W ≤ (fst A T).left ⁻¹ᵁ ⊤ from fun _ _ => trivial) (F.field i)

/-- Restricting a pulled back function pulls it back to the smaller open. -/
theorem map_pullSection {X Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ X) {U : X.left.Opens}
    {V V' : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (i : V' ≤ V) (a : Γ(X.left, U)) :
    Z.left.presheaf.map (homOfLE i).op (pullSection p h a) = pullSection p (i.trans h) a :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_map p.left h (homOfLE i).op) a

/-- Pulling back a restricted function is pulling back the function. -/
theorem pullSection_restrictSections {X Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ X)
    {U U' : X.left.Opens} (hU : U' ≤ U) {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U')
    (a : Γ(X.left, U)) :
    pullSection p h (restrictSections X hU a) =
      pullSection p (h.trans (p.left.preimage_mono hU)) a :=
  ConcreteCategory.congr_hom (Scheme.Hom.map_appLE p.left h (homOfLE hU).op) a

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- The operators of a connection along the frame are derivatives along the lifted fields. -/
theorem isDerivativeAlong_frameAct (C : ConnectionAlong (fst A T) (snd A T) N) (i : Fin F.rank) :
    Scheme.Modules.IsDerivativeAlong (globalDerivation (F.lift T i)) N (F.frameAct C i) := by
  refine Scheme.Modules.IsDerivativeAlong.of_leibniz_generators
    (isSheafDerivation_globalDerivation _) (fun h s => C.act_map _ h _ s) fun z => ?_
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := (fst A T).left z) trivial
  obtain ⟨W₀, hW₀, hzW₀, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := (snd A T).left z) trivial
  have hgen := closure_range_appLE_union_range_appLE hU hW₀
    (show IsPullback (fst A T).left (snd A T).left A.hom T.hom from
      IsPullback.of_hasPullback _ _) rfl
  refine ⟨_, hgen.1, ⟨hzU, hzW₀⟩, _, hgen.2, fun r hr W h s => hr.elim ?_ ?_⟩
  · rintro ⟨b, rfl⟩
    have hW : W ≤ (fst A T).left ⁻¹ᵁ U := h.trans inf_le_left
    have e := C.act_leibniz hW b (restrictVectorField (le_top : U ≤ ⊤) (F.field i)) s
    rw [C.act_restrict, C.act_restrict] at e
    have e₀ := map_pullSection (fst A T) (V := (fst A T).left ⁻¹ᵁ U ⊓ (snd A T).left ⁻¹ᵁ W₀)
      inf_le_left h b
    erw [e₀]
    rw [(F.isLiftedField_lift T i).fst]
    exact e
  · rintro ⟨b, rfl⟩
    have e₀ := map_pullSection (snd A T) (V := (fst A T).left ⁻¹ᵁ U ⊓ (snd A T).left ⁻¹ᵁ W₀)
      inf_le_right h b
    erw [e₀]
    rw [(F.isLiftedField_lift T i).snd, zero_smul, zero_add]
    exact C.act_const _ (h.trans inf_le_right) b _ s

/-- For a commutative group the operators along the frame commute. -/
theorem frameAct_comm [IsCommMonObj A] (C : ConnectionAlong (fst A T) (snd A T) N)
    (i j : Fin F.rank) (W : (A ⊗ T).left.Opens) (s : Γ(N, W)) :
    F.frameAct C i W (F.frameAct C j W s) = F.frameAct C j W (F.frameAct C i W s) := by
  refine sub_eq_zero.1 ((C.act_lie _ (F.field i) (F.field j) s).symm.trans ?_)
  rw [show (⁅F.field i, F.field j⁆ : vectorFields A ⊤) = 0 from F.bracket_eq_zero i j, map_zero,
    AddMonoidHom.zero_apply]

/-- The fields of the frame on an open. -/
def fieldOn (U : A.left.Opens) (i : Fin F.rank) : vectorFields A U :=
  restrictVectorField (le_top : U ≤ ⊤) (F.field i)

/-- The coordinates of vector fields in the frame. -/
def coord (U : A.left.Opens) :
    vectorFields A U ≃ₗ[Γ(A.left, U)] (Fin F.rank → Γ(A.left, U)) :=
  (LinearEquiv.ofBijective
    (Fintype.linearCombination Γ(A.left, U) (F.fieldOn U)) (F.bijective U)).symm

/-- A vector field is the combination of the frame with its coordinates. -/
theorem sum_coord (U : A.left.Opens) (P : vectorFields A U) :
    ∑ i, F.coord U P i • F.fieldOn U i = P :=
  (LinearEquiv.ofBijective
    (Fintype.linearCombination Γ(A.left, U) (F.fieldOn U)) (F.bijective U)).apply_symm_apply P

/-- Coordinates are determined by the combination. -/
theorem coord_eq {U : A.left.Opens} {P : vectorFields A U} {c : Fin F.rank → Γ(A.left, U)}
    (h : ∑ i, c i • F.fieldOn U i = P) : F.coord U P = c :=
  (F.bijective U).1 ((F.sum_coord U P).trans h.symm)

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- A connection is determined by its operators along the frame. -/
theorem eq_of_frameAct_eq {C C' : ConnectionAlong (fst A T) (snd A T) N}
    (h : ∀ i, F.frameAct C i = F.frameAct C' i) : C = C' := by
  have hact : ∀ (U : A.left.Opens) (V : (A ⊗ T).left.Opens) (hV : V ≤ (fst A T).left ⁻¹ᵁ U)
      (P : vectorFields A U) (s : Γ(N, V)), C.act hV P s = C'.act hV P s := fun U V hV P s => by
    have hi : ∀ i, C.act hV (F.fieldOn U i) s = C'.act hV (F.fieldOn U i) s := fun i => by
      exact (C.act_restrict le_top hV (F.field i) s).trans
        ((DFunLike.congr_fun (congrFun (h i) V) s).trans
          (C'.act_restrict le_top hV (F.field i) s).symm)
    let φ : vectorFields A U →+ Γ(N, V) := (AddMonoidHom.eval s).comp (C.act hV)
    let φ' : vectorFields A U →+ Γ(N, V) := (AddMonoidHom.eval s).comp (C'.act hV)
    change φ P = φ' P
    refine (congrArg φ (F.sum_coord U P).symm).trans
      (Eq.trans ?_ (congrArg φ' (F.sum_coord U P)))
    refine (map_sum φ _ _).trans (Eq.trans ?_ (map_sum φ' _ _).symm)
    exact Finset.sum_congr rfl fun i _ => (C.act_smul hV _ (F.fieldOn U i) s).trans
      ((congrArg (fun t : Γ(N, V) => pullSection (fst A T) hV (F.coord U P i) • t) (hi i)).trans
        (C'.act_smul hV _ (F.fieldOn U i) s).symm)
  have e : @C.act = @C'.act := by
    funext U V hV
    exact AddMonoidHom.ext fun P => AddMonoidHom.ext (hact U V hV P)
  cases C
  cases C'
  cases e
  rfl

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- Coordinates commute with restriction. -/
theorem coord_restrict {U U' : A.left.Opens} (hU : U' ≤ U) (P : vectorFields A U)
    (i : Fin F.rank) :
    F.coord U' (restrictVectorField hU P) i = restrictSections A hU (F.coord U P i) := by
  refine congrFun (F.coord_eq (c := fun i => restrictSections A hU (F.coord U P i)) ?_) i
  conv_rhs => rw [← F.sum_coord U P]
  let φ : vectorFields A U →+ vectorFields A U' :=
    AddMonoidHom.mk' (restrictVectorField hU) fun _ _ => rfl
  change _ = φ _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    (ConnectionAlong.restrictVectorField_smul hU _ (F.fieldOn U j)).symm

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- For a commutative group the coordinates of a bracket are `P(Q_i) - Q(P_i)`. -/
theorem coord_lie [IsCommMonObj A] {U : A.left.Opens} (P Q : vectorFields A U) (i : Fin F.rank) :
    F.coord U ⁅P, Q⁆ i =
      vectorFieldApply P (F.coord U Q i) - vectorFieldApply Q (F.coord U P i) := by
  refine congrFun (F.coord_eq (c := fun i =>
    vectorFieldApply P (F.coord U Q i) - vectorFieldApply Q (F.coord U P i)) ?_) i
  have hlie : ∀ (R v : vectorFields A U) (c : Γ(A.left, U)),
      ⁅R, c • v⁆ = c • ⁅R, v⁆ + vectorFieldApply R c • v := vectorFieldBracket_smul
  have h0 : ∀ j l, ⁅F.fieldOn U j, F.fieldOn U l⁆ = 0 := fun j l => by
    refine (restrictVectorField_lie (le_top : U ≤ ⊤) (F.field j) (F.field l)).symm.trans ?_
    rw [show (⁅F.field j, F.field l⁆ : vectorFields A ⊤) = 0 from F.bracket_eq_zero j l]
    rfl
  have hf : ∀ (R : vectorFields A U) (j : Fin F.rank),
      ⁅R, F.fieldOn U j⁆ =
        -∑ l, vectorFieldApply (F.fieldOn U j) (F.coord U R l) • F.fieldOn U l := fun R j => by
    rw [← lie_skew]
    conv_lhs => rw [← F.sum_coord U R, lie_sum]
    simp only [hlie, h0, smul_zero, zero_add]
  have happ : ∀ c : Γ(A.left, U), ∑ j, F.coord U Q j * vectorFieldApply (F.fieldOn U j) c =
      vectorFieldApply Q c := fun c => by
    conv_rhs => rw [← F.sum_coord U Q]
    refine (Eq.trans ?_ (sum_restrictVectorField_apply F.field (F.coord U Q)
      ⟨U, le_rfl⟩ c).symm)
    exact Finset.sum_congr rfl fun j _ => by rw [restrictSections_self]; rfl
  symm
  conv_lhs => rw [← F.sum_coord U Q, lie_sum]
  simp only [hlie, hf, smul_neg, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_neg_distrib,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, happ, sub_smul, Finset.sum_sub_distrib]
  abel

/-- Operators on a module combine by the coordinates of vector fields. -/
theorem exists_act {Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ A) {N : Z.left.Modules}
    (a : Fin F.rank → ∀ V : Z.left.Opens, Γ(N, V) →+ Γ(N, V)) :
    ∃ act : ∀ {U : A.left.Opens} {V : Z.left.Opens}, V ≤ p.left ⁻¹ᵁ U →
      vectorFields A U →+ Γ(N, V) →+ Γ(N, V),
      ∀ {U : A.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (P : vectorFields A U)
        (s : Γ(N, V)), act h P s = ∑ i, pullSection p h (F.coord U P i) • a i V s := by
  let B : ∀ {U : A.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (j : Fin F.rank),
      vectorFields A U → Γ(N, V) →+ Γ(N, V) := fun {U V} h j P =>
    (DistribSMul.toAddMonoidHom Γ(N, V) (pullSection p h (F.coord U P j))).comp (a j V)
  have hB : ∀ {U : A.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (j : Fin F.rank)
      (P Q : vectorFields A U), B h j (P + Q) = B h j P + B h j Q := fun {U V} h j P Q => by
    have e : pullSection p h (F.coord U (P + Q) j) =
        pullSection p h (F.coord U P j) + pullSection p h (F.coord U Q j) :=
      (congrArg (fun c : Fin F.rank → Γ(A.left, U) => pullSection p h (c j))
        (LinearEquiv.map_add (F.coord U) P Q)).trans (map_add (pullSection p h) _ _)
    exact AddMonoidHom.ext fun s =>
      (congrArg (fun x : Γ(Z.left, V) => x • a j V s) e).trans (add_smul _ _ _)
  exact ⟨fun {U V} h => AddMonoidHom.mk' (fun P => ∑ j, B h j P) fun P Q =>
    (Finset.sum_congr rfl fun j _ => hB h j P Q).trans Finset.sum_add_distrib,
    fun h P s => AddMonoidHom.finsetSum_apply (fun j => B h j P) Finset.univ s⟩

/-- The lifted derivations combine by the coordinates of a vector field to the action of it. -/
theorem sum_coord_mul {Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ A)
    {D : Fin F.rank → ∀ V : Z.left.Opens, Γ(Z.left, V) →+ Γ(Z.left, V)}
    (hfst : ∀ (i : Fin F.rank) {U : A.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
      (c : Γ(A.left, U)),
      D i V (pullSection p h c) = pullSection p h ((F.field i).1.1 ⟨U, le_top⟩ c))
    {U : A.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (P : vectorFields A U)
    (c : Γ(A.left, U)) :
    ∑ i, pullSection p h (F.coord U P i) * D i V (pullSection p h c) =
      pullSection p h (vectorFieldApply P c) := by
  conv_rhs => rw [← F.sum_coord U P]
  refine Eq.trans ?_ (congrArg (pullSection p h)
    (sum_restrictVectorField_apply F.field (F.coord U P) ⟨U, le_rfl⟩ c).symm)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg (pullSection p h (F.coord U P i) * ·) (hfst i h c)).trans
      ((map_mul (pullSection p h) _ _).symm.trans
        (congrArg (fun x => pullSection p h (x * (F.field i).1.1 ⟨U, le_top⟩ c))
          (restrictSections_self A U (F.coord U P i)).symm))

set_option maxHeartbeats 1000000 in
-- many sums over the frame
/-- Commuting derivatives along derivations of `Z = A × S` lifting the frame and killing the
functions of `S` are the values on the frame of a connection along `p : Z ⟶ A` over
`q : Z ⟶ S`. -/
theorem exists_connectionAlong [IsCommMonObj A] {Z S : Over (Spec (CommRingCat.of k))} (p : Z ⟶ A)
    (q : Z ⟶ S) (hZ : IsPullback p.left q.left A.hom S.hom) {N : Z.left.Modules}
    {D : Fin F.rank → ∀ V : Z.left.Opens, Γ(Z.left, V) →+ Γ(Z.left, V)}
    (hfst : ∀ (i : Fin F.rank) {U : A.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
      (c : Γ(A.left, U)),
      D i V (pullSection p h c) = pullSection p h ((F.field i).1.1 ⟨U, le_top⟩ c))
    (hsnd : ∀ (i : Fin F.rank) {W : S.left.Opens} {V : Z.left.Opens} (h : V ≤ q.left ⁻¹ᵁ W)
      (r : Γ(S.left, W)), D i V (pullSection q h r) = 0)
    (a : Fin F.rank → ∀ V : Z.left.Opens, Γ(N, V) →+ Γ(N, V))
    (ha : ∀ i, Scheme.Modules.IsDerivativeAlong (D i) N (a i))
    (hcomm : ∀ i j V s, a i V (a j V s) = a j V (a i V s)) :
    ∃ C : ConnectionAlong p q N, ∀ (i : Fin F.rank) (V : Z.left.Opens)
      (h : V ≤ p.left ⁻¹ᵁ ⊤) (s : Γ(N, V)), C.act h (F.field i) s = a i V s := by
  obtain ⟨act, hact⟩ := F.exists_act p a
  refine ⟨{
    isPullback := hZ
    act := act
    act_map := fun {U V V'} h i P s => ?_
    act_restrict := fun {U U' V} hU h P s => ?_
    act_smul := fun {U V} h c P s => ?_
    act_leibniz := fun {U V} h c P s => ?_
    act_const := fun {U V W} h hW r P s => ?_
    act_lie := fun {U V} h P Q s => ?_ }, fun i W h s => ?_⟩
  · refine (congrArg (restrictModuleSection N i) (hact h P s)).trans
      (Eq.trans ?_ (hact (i.trans h) P _).symm)
    refine (map_sum (restrictModuleSection N i) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine (Scheme.Modules.res_smul i _ _).trans ?_
    exact congrArg₂ (fun (x : Γ(Z.left, V')) (y : Γ(N, V')) => x • y)
      (map_pullSection p h i _) ((ha j).res i s)
  · refine (hact h _ s).trans (Eq.trans ?_ (hact _ P s).symm)
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun x : Γ(Z.left, V) => x • a j V s)
      ((congrArg (pullSection p h) (F.coord_restrict hU P j)).trans
        (pullSection_restrictSections p hU h (F.coord U P j)))
  · refine (hact h _ s).trans (Eq.trans ?_
      (congrArg (fun t : Γ(N, V) => pullSection p h c • t) (hact h P s)).symm)
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) Finset.smul_sum.symm
    have e : F.coord U (c • P) j = c * F.coord U P j := by
      rw [LinearEquiv.map_smul]
      rfl
    exact (congrArg (fun x => pullSection p h x • a j V s) e).trans
      ((congrArg (fun x : Γ(Z.left, V) => x • a j V s) (map_mul _ _ _)).trans (mul_smul _ _ _))
  · have e : ∀ j, pullSection p h (F.coord U P j) • a j V (pullSection p h c • s) =
        (pullSection p h (F.coord U P j) * D j V (pullSection p h c)) • s +
          pullSection p h c • (pullSection p h (F.coord U P j) • a j V s) := fun j =>
      (congrArg (fun t : Γ(N, V) => pullSection p h (F.coord U P j) • t) ((ha j).smul V _ s)).trans
        ((smul_add _ _ _).trans (congrArg₂ (· + ·) (smul_smul _ _ _) (smul_comm _ _ _)))
    refine (hact h P _).trans ((Finset.sum_congr rfl fun j _ => e j).trans ?_)
    refine Finset.sum_add_distrib.trans (congrArg₂ (· + ·) ?_ ?_)
    · exact Finset.sum_smul.symm.trans
        (congrArg (fun x : Γ(Z.left, V) => x • s) (F.sum_coord_mul p hfst h P c))
    · exact Finset.smul_sum.symm.trans
        (congrArg (fun t : Γ(N, V) => pullSection p h c • t) (hact h P s).symm)
  · have e : ∀ j, pullSection p h (F.coord U P j) • a j V (pullSection q hW r • s) =
        pullSection q hW r • (pullSection p h (F.coord U P j) • a j V s) := fun j =>
      (congrArg (fun t : Γ(N, V) => pullSection p h (F.coord U P j) • t)
        (((ha j).smul V _ s).trans ((congrArg (fun x : Γ(Z.left, V) => x • s +
          pullSection q hW r • a j V s) (hsnd j hW r)).trans
            ((congrArg (· + _) (zero_smul _ s)).trans (zero_add _))))).trans (smul_comm _ _ _)
    refine (hact h P _).trans ((Finset.sum_congr rfl fun j _ => e j).trans ?_)
    exact Finset.smul_sum.symm.trans
      (congrArg (fun t : Γ(N, V) => pullSection q hW r • t) (hact h P s).symm)
  · refine (hact h _ s).trans ?_
    refine (Finset.sum_congr rfl fun j _ => congrArg (fun x : Γ(Z.left, V) => x • a j V s) ?_).trans
      (sum_smul_sub_sum_smul (R := Γ(Z.left, V)) (fun j => a j V) s
        (fun j => pullSection p h (F.coord U P j)) (fun j => pullSection p h (F.coord U Q j))
        (fun i j => D i V (pullSection p h (F.coord U Q j)))
        (fun i j => D i V (pullSection p h (F.coord U P j)))
        (fun i j t => (ha i).smul V _ t) (fun i j t => (ha i).smul V _ t)
        (fun i j => hcomm i j V s)).symm |>.trans ?_
    · exact (congrArg (pullSection p h) (F.coord_lie P Q j)).trans ((map_sub _ _ _).trans
        (congrArg₂ (· - ·) (F.sum_coord_mul p hfst h P _).symm
          (F.sum_coord_mul p hfst h Q _).symm))
    · exact congrArg₂ (· - ·)
        ((congrArg (act h P) (hact h Q s)).trans (hact h P _)).symm
        ((congrArg (act h Q) (hact h P s)).trans (hact h Q _)).symm
  · refine (hact h _ s).trans ?_
    rw [F.coord_eq (c := Pi.single i 1) (P := F.field i) ?_, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, map_one, one_smul]
    · exact fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_smul]
    · exact fun hi => absurd (Finset.mem_univ i) hi
    · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
        (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_smul]
      rfl

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- Commuting derivatives along the lifted fields of a commutative group come from exactly one
connection. -/
theorem existsUnique_connection [IsCommMonObj A]
    (a : Fin F.rank → ∀ W : (A ⊗ T).left.Opens, Γ(N, W) →+ Γ(N, W))
    (ha : ∀ i, Scheme.Modules.IsDerivativeAlong (globalDerivation (F.lift T i)) N (a i))
    (hcomm : ∀ i j W s, a i W (a j W s) = a j W (a i W s)) :
    ∃! C : ConnectionAlong (fst A T) (snd A T) N, ∀ i, F.frameAct C i = a i := by
  obtain ⟨C, hC⟩ := F.exists_connectionAlong (fst A T) (snd A T) (IsPullback.of_hasPullback _ _)
    (D := fun i => globalDerivation (F.lift T i)) (fun i => (F.isLiftedField_lift T i).fst)
    (fun i => (F.isLiftedField_lift T i).snd) a ha hcomm
  refine ⟨C, fun i => funext fun W => AddMonoidHom.ext fun s => hC i W _ s, fun C' hC' => ?_⟩
  exact F.eq_of_frameAct_eq fun i =>
    (hC' i).trans (funext fun W => AddMonoidHom.ext fun s => (hC i W _ s).symm)

end InvariantFrame

end ClassicalLanglands

end
