import Canon.CobordismGeneral.Algebras.Proofs.ChainGlue
import Canon.CobordismGeneral.Algebras.Proofs.GlueModel

/-!
# Chains glue

Two chains of bimodules with an isomorphism of the algebras at the ends to be joined are, up to
isomorphism, the two parts of one chain: its carriers across the junction are tensor products
over the algebra there.

## Main results

* `CobordismGeneral.Algebras.Chain.exists_glue`
-/

open CategoryTheory Simplicial

noncomputable section

namespace CobordismGeneral.Algebras

variable {k : Type} [Field k] {a b : ℕ}

/-- The side of a vertex of `a + b` steps: up to `a` in the first part, after it in the second. -/
def side (i : Fin (a + b + 1)) : Side a b :=
  if h : i.val ≤ a then .inl ⟨i.val, Nat.lt_succ_of_le h⟩ else .inr ⟨i.val - a - 1, by omega⟩

/-- The sides respect the order. -/
theorem sideLe_side (i j : Fin (a + b + 1)) (h : i ≤ j) : SideLe (side i) (side j) := by
  have h' : i.val ≤ j.val := h
  unfold side
  split_ifs with hi hj hj
  · exact h'
  · trivial
  · omega
  · change i.val - a - 1 ≤ j.val - a - 1
    omega

/-- The vertices of the first part are on the first side. -/
theorem side_headVertex (i : Fin (a + 1)) : side (headVertex a b i) = .inl i := by
  have h : (headVertex a b i).val = i.val := Nat.add_zero _
  unfold side
  rw [dif_pos (h.trans_le (Nat.le_of_lt_succ i.2))]
  exact congrArg Sum.inl (Fin.ext h)

/-- The vertices of the second part are the junction and those of the second side. -/
theorem side_tailVertex (i : Fin (b + 1)) : side (tailVertex a b i) = Junction.tailSide i := by
  induction i using Fin.cases with
  | zero =>
    have h : (tailVertex a b 0).val = a := (tailVertex_val 0).trans (Nat.zero_add a)
    unfold side
    rw [dif_pos h.le]
    exact congrArg Sum.inl (Fin.ext h)
  | succ i =>
    have h : (tailVertex a b i.succ).val = i.val + 1 + a := tailVertex_val i.succ
    unfold side
    rw [dif_neg (show ¬ (tailVertex a b i.succ).val ≤ a by omega)]
    exact congrArg Sum.inr (Fin.ext (show (tailVertex a b i.succ).val - a - 1 = i.val by omega))

namespace Junction

variable {X : ChainModel k a} {Y : ChainModel k b} (J : Junction X Y)

/-- The carriers over equal vertices. -/
def castEquiv {s t s' t' : Side a b} (hs : s = s') (ht : t = t') :
    J.obj s t ≃ₗ[k] J.obj s' t' := by
  subst hs ht
  exact LinearEquiv.refl k _

/-- The units over equal vertices. -/
theorem castEquiv_one {s s' : Side a b} (h : s = s') : J.castEquiv h h (J.one s) = J.one s' := by
  subst h
  rfl

/-- The compositions over equal vertices. -/
theorem castEquiv_comp {s t v s' t' v' : Side a b} (hs : s = s') (ht : t = t') (hv : v = v')
    (h₁ : SideLe s t) (h₂ : SideLe t v) (h₁' : SideLe s' t') (h₂' : SideLe t' v')
    (x : J.obj s t) (y : J.obj t v) :
    J.castEquiv hs hv (J.comp h₁ h₂ x y) =
      J.comp h₁' h₂' (J.castEquiv hs ht x) (J.castEquiv ht hv y) := by
  subst hs ht hv
  rfl

variable (hX : ∀ i j, i ≤ j → Module.rank k (X.V i j) ≤ Cardinal.aleph0)
  (hY : ∀ i j, i ≤ j → Module.rank k (Y.V i j) ≤ Cardinal.aleph0)

/-- The isomorphism of a carrier of the glued model with its subspace of the countable space. -/
def gluedCarrier {i j : Fin (a + b + 1)} (h : i ≤ j) :
    J.obj (side i) (side j) ≃ₗ[k] carrierOf k (J.obj (side i) (side j))
      (J.rank_obj_le hX hY (sideLe_side i j h)) :=
  carrierEquiv k _ _

/-- The glued chain. -/
def gluedChain : Chain k (a + b) :=
  (J.pullModel side sideLe_side).toChain
    (fun i j h => carrierOf k (J.obj (side i) (side j)) (J.rank_obj_le hX hY (sideLe_side i j h)))
    fun _ _ h => J.gluedCarrier hX hY h

variable {q : ℕ}

/-- A part of the glued chain is any chain that the model reads as it. -/
def partIso (θ : Fin (q + 1) →o Fin (a + b + 1)) (τ : Fin (q + 1) → Side a b)
    (hτ : ∀ i j, i ≤ j → SideLe (τ i) (τ j)) (hθ : ∀ i, side (θ i) = τ i) (T : Chain k q)
    (f : ∀ i j (h : i ≤ j), J.obj (τ i) (τ j) ≃ₗ[k] T.car i j h)
    (f_one : ∀ i, f i i le_rfl (J.one (τ i)) = T.one i)
    (f_comp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l) x y,
      f i l (hij.trans hjl) (J.comp (hτ i j hij) (hτ j l hjl) x y) =
        T.comp hij hjl (f i j hij x) (f j l hjl y)) :
    (Chain.restrict θ).obj (J.gluedChain hX hY) ≅ T :=
  Chain.isoMk
    (fun {i j} hij => (J.gluedCarrier hX hY (θ.monotone hij)).symm.trans
      ((J.castEquiv (hθ i) (hθ j)).trans (f i j hij)))
    (fun i => by
      change f i i le_rfl (J.castEquiv (hθ i) (hθ i) ((J.gluedCarrier hX hY _).symm
        (J.gluedCarrier hX hY (le_refl (θ i)) (J.one (side (θ i)))))) = _
      rw [LinearEquiv.symm_apply_apply, castEquiv_one, f_one])
    fun {i j l} hij hjl x y => by
      obtain ⟨u, rfl⟩ := (J.gluedCarrier hX hY (θ.monotone hij)).surjective x
      obtain ⟨v, rfl⟩ := (J.gluedCarrier hX hY (θ.monotone hjl)).surjective y
      change f i l (hij.trans hjl) (J.castEquiv (hθ i) (hθ l)
        ((J.gluedCarrier hX hY (θ.monotone (hij.trans hjl))).symm
          (J.gluedCarrier hX hY (θ.monotone (hij.trans hjl))
            (J.comp (sideLe_side _ _ (θ.monotone hij)) (sideLe_side _ _ (θ.monotone hjl))
              ((J.gluedCarrier hX hY (θ.monotone hij)).symm
                (J.gluedCarrier hX hY (θ.monotone hij) u))
              ((J.gluedCarrier hX hY (θ.monotone hjl)).symm
                (J.gluedCarrier hX hY (θ.monotone hjl) v)))))) =
        T.comp hij hjl (f i j hij (J.castEquiv (hθ i) (hθ j) ((J.gluedCarrier hX hY _).symm
          (J.gluedCarrier hX hY (θ.monotone hij) u))))
          (f j l hjl (J.castEquiv (hθ j) (hθ l) ((J.gluedCarrier hX hY _).symm
            (J.gluedCarrier hX hY (θ.monotone hjl) v))))
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
        J.castEquiv_comp (hθ i) (hθ j) (hθ l) _ _ (hτ i j hij) (hτ j l hjl), f_comp]

end Junction

namespace Chain

variable {x : Chain k a} {y : Chain k b}

/-- The junction given by an isomorphism of the last vertex of one chain with the first vertex of
another. -/
def junctionOfIso
    (φ : (restrict (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).toOrderHom).obj x ≅
      (restrict (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).toOrderHom).obj y) :
    Junction x.toModel y.toModel where
  equiv := ((x.toModelEquiv le_rfl).trans (isoApp φ (le_refl (0 : Fin 1)))).trans
    (y.toModelEquiv le_rfl).symm
  map_one := funext fun _ => φ.hom.map_one 0
  map_comp c d := funext fun _ =>
    φ.hom.map_comp (le_refl (0 : Fin 1)) (le_refl (0 : Fin 1)) (c ⟨le_rfl⟩) (d ⟨le_rfl⟩)

/-- The carriers of the model of a chain have countable dimension. -/
theorem rank_toModel_le {p : ℕ} (C : Chain k p) (i j : Fin (p + 1)) (h : i ≤ j) :
    Module.rank k (C.toModel.V i j) ≤ Cardinal.aleph0 :=
  rank_le_aleph0_of_injective (Y := C.car i j h) (rank_carrier_le _)
    (f := (C.toModelEquiv h : C.toModel.V i j →ₗ[k] C.car i j h))
    (hf := (C.toModelEquiv h).injective)

/-- Two chains with an isomorphism of the algebras to be joined are, up to isomorphism, the parts
of one chain, compatibly with that isomorphism. -/
theorem exists_glue (x : Chain k a) (y : Chain k b)
    (φ : (restrict (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).toOrderHom).obj x ≅
      (restrict (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).toOrderHom).obj y) :
    ∃ (z : Chain k (a + b)) (e₁ : (restrict (headVertex a b)).obj z ≅ x)
      (e₂ : (restrict (tailVertex a b)).obj z ≅ y),
      HEq ((restrict (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).toOrderHom).map e₁.hom ≫ φ.hom)
        ((restrict (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).toOrderHom).map e₂.hom) := by
  let J := junctionOfIso φ
  let z := J.gluedChain x.rank_toModel_le y.rank_toModel_le
  let e₁ : (restrict (headVertex a b)).obj z ≅ x :=
    J.partIso _ _ (headVertex a b) Sum.inl (fun _ _ h => h) side_headVertex x
      (fun _ _ h => x.toModelEquiv h) (fun _ => rfl) fun _ _ _ _ _ _ _ => rfl
  let e₂ : (restrict (tailVertex a b)).obj z ≅ y :=
    J.partIso _ _ (tailVertex a b) Junction.tailSide (fun _ _ h => Junction.sideLe_tailSide h)
      side_tailVertex y (fun i j h => (J.tailEquiv i j h).trans (y.toModelEquiv h))
      (fun i => congrArg (y.toModelEquiv le_rfl) (J.tailEquiv_one i))
      fun _ _ _ hij hjl u v =>
        congrArg (y.toModelEquiv (hij.trans hjl)) (J.tailEquiv_comp hij hjl u v)
  refine ⟨z, e₁, e₂, ?_⟩
  have key : ∀ (o o' : Fin (a + b + 1)) (_ : o = o')
      (f : (restrict (OrderHom.const (Fin (0 + 1)) o)).obj z ⟶
        (restrict (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).toOrderHom).obj y)
      (g : (restrict (OrderHom.const (Fin (0 + 1)) o')).obj z ⟶
        (restrict (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).toOrderHom).obj y),
      (∀ (v : z.car o o le_rfl) (v' : z.car o' o' le_rfl), (v : CountableSpace k) = v' →
        Hom.app f (le_refl (0 : Fin 1)) v = Hom.app g (le_refl (0 : Fin 1)) v') → HEq f g := by
    rintro o _ rfl f g h
    refine heq_of_eq (hom_ext fun i j _ v => ?_)
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact h v v rfl
  have ho : headVertex a b (Fin.last a) = tailVertex a b 0 :=
    Fin.ext ((Nat.add_zero a).trans ((tailVertex_val 0).trans (Nat.zero_add a)).symm)
  refine key _ _ ho _ _ fun v v' hv => ?_
  have hw : ∀ (o o' : Fin (a + b + 1)) (_ : o = o') (hs : side o = .inl (Fin.last a))
      (hs' : side o' = .inl (Fin.last a)) (u : z.car o o le_rfl) (u' : z.car o' o' le_rfl),
      (u : CountableSpace k) = u' →
        J.castEquiv hs hs ((J.gluedCarrier x.rank_toModel_le y.rank_toModel_le le_rfl).symm u) =
          J.castEquiv hs' hs'
            ((J.gluedCarrier x.rank_toModel_le y.rank_toModel_le le_rfl).symm u') := by
    rintro o _ rfl hs hs' u u' h
    obtain rfl := Subtype.ext h
    rfl
  let c {o : Fin (a + b + 1)} (u : z.car o o le_rfl) : J.obj (side o) (side o) :=
    (J.gluedCarrier x.rank_toModel_le y.rank_toModel_le le_rfl).symm u
  change isoApp φ (le_refl (0 : Fin 1)) (x.toModelEquiv (le_refl (Fin.last a))
      (J.castEquiv (side_headVertex (Fin.last a)) (side_headVertex (Fin.last a)) (c v))) =
    y.toModelEquiv (le_refl (0 : Fin (b + 1)))
      (J.equiv (J.castEquiv (side_tailVertex 0) (side_tailVertex 0) (c v')))
  rw [hw _ _ ho (side_headVertex (Fin.last a)) (side_tailVertex 0) v v' hv]
  exact ((y.toModelEquiv (le_refl (0 : Fin (b + 1)))).apply_symm_apply _).symm

end Chain

end CobordismGeneral.Algebras
