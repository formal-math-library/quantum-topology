import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.Frobenius
import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.Points

/-!
# Endomorphisms of a formal group law as points

An endomorphism of a formal group law `F` is a point `f` of `F` in one variable, without constant
term, with `f(x + y) = f(x) + f(y)` for the sum under `F`.
-/

noncomputable section

open MvPowerSeries ComplementaryLemmas.FunctionalEquation

namespace ComplementaryLemmas.FormalGroup

variable {R S : Type*} [CommRing R] [CommRing S] {F G : FormalGroup R} {σ τ : Type*}

/-- A homomorphism `α : F → G` takes the points of `F` additively to those of `G`. -/
def homPoint (α : F.Hom G) (σ : Type*) : F.Point σ →+ G.Point σ where
  toFun x := ⟨α.toPowerSeries.subst x.val, IsNilpotent_subst x.2.const (by
    have h : constantCoeff α.toPowerSeries = 0 := α.constantCoeff_eq_zero
    rw [h]
    exact IsNilpotent.zero)⟩
  map_zero' := Subtype.ext (PowerSeries.subst_zero_of_constantCoeff_zero α.constantCoeff_eq_zero)
  map_add' x y := Subtype.ext <| by
    have hs := hasSubst_pair F x y
    have hX (i : Fin 2) : constantCoeff
        (α.toPowerSeries.subst (X i : MvPowerSeries (Fin 2) R)) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ α.constantCoeff_eq_zero
    have h := congrArg (MvPowerSeries.subst ![x.val, y.val]) α.map_add
    rw [PowerSeries.subst, subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff).const hs,
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hX) hs] at h
    refine h.trans ?_
    change _ = G.toPowerSeries.subst
      ![α.toPowerSeries.subst x.val, α.toPowerSeries.subst y.val]
    congr 1
    funext i
    rw [PowerSeries.subst, subst_comp_subst_apply (PowerSeries.HasSubst.X i).const hs,
      subst_X hs]
    fin_cases i <;> rfl

/-- The image of a point `x` under `α` is the power series `α(x)`. -/
theorem val_homPoint (α : F.Hom G) (x : F.Point σ) :
    (homPoint α σ x).val = α.toPowerSeries.subst x.val := rfl

variable (G) in
/-- Substitution into the points of `G` is additive. -/
def substPoint {a : σ → MvPowerSeries τ R} (ha : HasSubst a) : G.Point σ →+ G.Point τ where
  toFun f := ⟨f.val.subst a, IsNilpotent_subst ha f.2⟩
  map_zero' := Subtype.ext <| by
    change (0 : MvPowerSeries σ R).subst a = 0
    rw [← coe_substAlgHom ha, map_zero]
  map_add' f g := Subtype.ext <| by
    change (G.toPowerSeries.subst ![f.val, g.val]).subst a =
      G.toPowerSeries.subst ![f.val.subst a, g.val.subst a]
    rw [subst_comp_subst_apply (hasSubst_pair G f g) ha]
    congr 1
    funext i
    fin_cases i <;> rfl

/-- The value of a point after a substitution of the variables. -/
theorem val_substPoint {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (f : G.Point σ) :
    (substPoint G ha f).val = f.val.subst a := rfl

variable (G) in
/-- The points of `G` in one variable take values at every series with nilpotent constant term,
additively. -/
def evalPoint {a : MvPowerSeries τ R} (ha : PowerSeries.HasSubst a) :
    G.Point Unit →+ G.Point τ := substPoint G ha.const

/-- The value of a point in one variable at a series `a`. -/
theorem val_evalPoint {a : MvPowerSeries τ R} (ha : PowerSeries.HasSubst a) (f : G.Point Unit) :
    (evalPoint G ha f).val = PowerSeries.subst a f.val := rfl

/-- The formal group law may be substituted into power series in one variable. -/
theorem hasSubst_law (F : FormalGroup R) : PowerSeries.HasSubst F.toPowerSeries :=
  PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff

/-- A point `f` of `G` in one variable, without constant term, with `f(F(X, Y)) = f(X) +_G f(Y)` is
a homomorphism `F → G`. -/
def homOfPoint (f : G.Point Unit) (h0 : constantCoeff f.val = 0)
    (h : evalPoint G (hasSubst_law F) f =
      evalPoint G (PowerSeries.HasSubst.X (0 : Fin 2)) f +
        evalPoint G (PowerSeries.HasSubst.X 1) f) : F.Hom G where
  toPowerSeries := f.val
  constantCoeff_eq_zero := h0
  map_add := by
    refine (congrArg Subtype.val h).trans ?_
    change G.toPowerSeries.subst ![_, _] = _
    congr 1
    funext i
    fin_cases i <;> rfl

/-- A homomorphism `α : F → G` as a point of `G` in one variable. -/
def pointOfHom (α : F.Hom G) : G.Point Unit :=
  ⟨α.toPowerSeries, PowerSeries.HasSubst.of_constantCoeff_zero α.constantCoeff_eq_zero⟩

/-- The point of a homomorphism has constant coefficient `0`. -/
theorem constantCoeff_pointOfHom (α : F.Hom G) : constantCoeff (pointOfHom α).val = 0 :=
  α.constantCoeff_eq_zero

/-- A homomorphism `α : F → G` satisfies `α(F(X, Y)) = α(X) +_G α(Y)`. -/
theorem evalPoint_pointOfHom (α : F.Hom G) : evalPoint G (hasSubst_law F) (pointOfHom α) =
    evalPoint G (PowerSeries.HasSubst.X (0 : Fin 2)) (pointOfHom α) +
      evalPoint G (PowerSeries.HasSubst.X 1) (pointOfHom α) := Subtype.ext <| by
  refine α.map_add.trans ?_
  change _ = G.toPowerSeries.subst ![_, _]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The sum of two homomorphisms to a commutative law is a homomorphism. -/
theorem exists_hom_add [G.IsComm] (α β : F.Hom G) :
    ∃ γ : F.Hom G, pointOfHom γ = pointOfHom α + pointOfHom β :=
  ⟨homOfPoint (pointOfHom α + pointOfHom β) (coeff_add_of_constantCoeff G
    (constantCoeff_pointOfHom α) (constantCoeff_pointOfHom β)).1 (by
      rw [map_add, map_add, map_add, evalPoint_pointOfHom, evalPoint_pointOfHom,
        add_add_add_comm]), rfl⟩

/-- The difference of two homomorphisms to a commutative law is a homomorphism. Its series is the
difference of the series up to a unit. -/
theorem exists_hom_sub [G.IsComm] (α β : F.Hom G) : ∃ (γ : F.Hom G) (u : (PowerSeries R)ˣ),
    pointOfHom α = pointOfHom γ + pointOfHom β ∧
      γ.toPowerSeries = (α.toPowerSeries - β.toPowerSeries) * u := by
  obtain ⟨d, u, hd, hu⟩ := exists_eq_add G (pointOfHom α) (pointOfHom β)
  have h0 : constantCoeff d.val = 0 := by
    rw [hu, map_mul, map_sub, constantCoeff_pointOfHom, constantCoeff_pointOfHom, sub_zero,
      zero_mul]
  refine ⟨homOfPoint d h0 ?_, u, hd, hu⟩
  have h := evalPoint_pointOfHom α
  rw [hd, map_add, map_add, map_add, evalPoint_pointOfHom β, add_add_add_comm] at h
  exact point_add_right_cancel G h

variable (F) in
/-- A ring homomorphism `φ : R → S` takes the points of `F` additively to those of `φ_* F`. -/
def mapPoint (φ : R →+* S) (σ : Type*) : F.Point σ →+ (F.map φ).Point σ where
  toFun x := ⟨x.val.map φ, by
    rw [PowerSeries.HasSubst, constantCoeff_map]
    exact x.2.map φ⟩
  map_zero' := Subtype.ext (map_zero (MvPowerSeries.map φ))
  map_add' x y := Subtype.ext <| by
    change (F.toPowerSeries.subst ![x.val, y.val]).map φ =
      (F.map φ).toPowerSeries.subst ![x.val.map φ, y.val.map φ]
    rw [map_subst (hasSubst_pair F x y), FormalGroup.map_toPowerSeries]
    congr 1
    funext i
    fin_cases i <;> rfl

/-- The value of a point after a change of the coefficients. -/
theorem val_mapPoint (φ : R →+* S) (x : F.Point σ) : (mapPoint F φ σ x).val = x.val.map φ := rfl

/-- Series that a ring homomorphism identifies differ by a series with coefficients in its
kernel. -/
theorem sub_mem_coeffIdeal_ker {φ : R →+* S} {f g : MvPowerSeries σ R} (h : f.map φ = g.map φ) :
    f - g ∈ coeffIdeal σ (RingHom.ker φ) := mem_coeffIdeal.2 fun d ↦ by
  rw [RingHom.mem_ker, ← coeff_map, map_sub, h, sub_self, map_zero]

/-- A change of the coefficients keeps series that may be substituted. -/
theorem hasSubst_map (φ : R →+* S) {a : MvPowerSeries τ R} (ha : PowerSeries.HasSubst a) :
    PowerSeries.HasSubst (a.map φ) := by
  rw [PowerSeries.HasSubst, constantCoeff_map]
  exact IsNilpotent.map ha φ

/-- Ring homomorphisms are compatible with the values of points. -/
theorem mapPoint_evalPoint (φ : R →+* S) {a : MvPowerSeries τ R} (ha : PowerSeries.HasSubst a)
    (f : F.Point Unit) : mapPoint F φ τ (evalPoint F ha f) =
      evalPoint (F.map φ) (hasSubst_map φ ha) (mapPoint F φ Unit f) :=
  Subtype.ext (map_subst ha.const f.val)

/-- Let `φ : R → S` be surjective with nilpotent kernel `I ∋ p`, `I ^ (s + 1) = 0`. Then `p ^ s`
times an endomorphism of `φ_* F` lifts to an endomorphism of `F`, with linear coefficient divisible
by `p ^ s`. -/
theorem exists_hom_lift [F.IsComm] {φ : R →+* S} (hφ : Function.Surjective φ) {p s : ℕ}
    (hp : φ p = 0) (hs : RingHom.ker φ ^ (s + 1) = ⊥) (α : (F.map φ).Hom (F.map φ)) :
    ∃ β : F.Hom F, mapPoint F φ Unit (pointOfHom β) = p ^ s • pointOfHom α ∧
      ∃ c : R, PowerSeries.coeff 1 β.toPowerSeries = p ^ s * c := by
  choose g hg using hφ
  let H : PowerSeries R := PowerSeries.mk fun n ↦
    if n = 0 then 0 else g (PowerSeries.coeff n α.toPowerSeries)
  have H0 : constantCoeff H = 0 := by
    change PowerSeries.constantCoeff H = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, if_pos rfl]
  have HH : PowerSeries.map φ H = α.toPowerSeries := PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs with hn
    · rw [hn, map_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, α.constantCoeff_eq_zero]
    · exact hg _
  let x : F.Point Unit := ⟨H, PowerSeries.HasSubst.of_constantCoeff_zero H0⟩
  have hx : mapPoint F φ Unit x = pointOfHom α := Subtype.ext HH
  obtain ⟨h0, h1⟩ := coeff_nsmul_of_constantCoeff F (x := x) H0 (p ^ s)
  have key : evalPoint F (hasSubst_law F) (p ^ s • x) =
      evalPoint F (PowerSeries.HasSubst.X (0 : Fin 2)) (p ^ s • x) +
        evalPoint F (PowerSeries.HasSubst.X 1) (p ^ s • x) := by
    have e (i : Fin 2) : mapPoint F φ (Fin 2) (evalPoint F (PowerSeries.HasSubst.X i) x) =
        evalPoint (F.map φ) (PowerSeries.HasSubst.X i) (pointOfHom α) := by
      rw [mapPoint_evalPoint, hx]
      exact Subtype.ext (by rw [val_evalPoint, val_evalPoint, map_X])
    rw [map_nsmul, map_nsmul, map_nsmul, ← nsmul_add]
    refine pow_nsmul_eq_of_sub_mem F ((RingHom.mem_ker).2 hp) hs (sub_mem_coeffIdeal_ker ?_)
    refine congrArg Subtype.val (a₁ := mapPoint F φ _ _) (a₂ := mapPoint F φ _ _) ?_
    rw [mapPoint_evalPoint, hx, map_add, e, e]
    exact evalPoint_pointOfHom α
  refine ⟨homOfPoint (p ^ s • x) h0 key, ?_, PowerSeries.coeff 1 H, ?_⟩
  · have e : pointOfHom (homOfPoint (p ^ s • x) h0 key) = p ^ s • x := rfl
    rw [e, map_nsmul, hx]
  · exact h1.trans (by push_cast; rfl)

end ComplementaryLemmas.FormalGroup
