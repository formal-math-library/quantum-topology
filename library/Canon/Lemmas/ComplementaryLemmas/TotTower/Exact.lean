/-
The exact sequences of the homotopy fibres in a tower of based spaces.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.Differential

/-!
# The exact sequences of the homotopy fibres in a tower

For `k ≤ j ≤ i` the homotopy fibres `F(i, j)`, `F(i, k)` and `F(j, k)` of a tower of based spaces
have a long exact sequence of homotopy groups. The boundary map `πₙ₊₁ F(j, k) → πₙ F(i, j)` is the
one in the definition of the homotopy spectral sequence of the tower.
-/

universe u

open CategoryTheory Opposite
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas

variable {X Y Z : PointedTop.{u}}

/-- The map of homotopy groups of a composition is the composition of the maps. -/
theorem basedHomotopyMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (x : HomotopyGroup (Fin n) X X.base) :
    basedHomotopyMap (f ≫ g) n x = basedHomotopyMap g n (basedHomotopyMap f n x) := by
  induction x using Quotient.inductionOn with
  | _ γ => rfl

/-- The identity induces the identity on homotopy groups. -/
theorem basedHomotopyMap_id (n : ℕ) (x : HomotopyGroup (Fin n) X X.base) :
    basedHomotopyMap (𝟙 X) n x = x := by
  induction x using Quotient.inductionOn with
  | _ γ => rfl

/-- The map that a based map induces on homotopy groups sends the trivial element to the trivial
element. -/
theorem basedHomotopyMap_const (f : X ⟶ Y) (n : ℕ) :
    basedHomotopyMap f n (Quotient.mk' GenLoop.const) = Quotient.mk' GenLoop.const :=
  congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => f.2)

/-- A homotopy of based maps that keeps the base point fixed: the maps induce the same map of
homotopy groups. -/
theorem basedHomotopyMap_eq_of_homotopy (f g : X ⟶ Y) (H : C(I × X, Y))
    (h₀ : ∀ x, H (0, x) = f.1 x) (h₁ : ∀ x, H (1, x) = g.1 x) (hb : ∀ t, H (t, X.base) = Y.base)
    (n : ℕ) (a : HomotopyGroup (Fin n) X X.base) :
    basedHomotopyMap f n a = basedHomotopyMap g n a := by
  induction a using Quotient.inductionOn with
  | _ γ =>
    exact Quotient.sound ⟨{
      toFun := fun q => H (q.1, γ q.2)
      continuous_toFun := H.continuous.comp
        (continuous_fst.prodMk (γ.1.continuous.comp continuous_snd))
      map_zero_left := fun y => h₀ (γ y)
      map_one_left := fun y => h₁ (γ y)
      prop' := fun t y hy => by
        have hy' : γ y = X.base := γ.2 y hy
        show H (t, γ y) = f.1 (γ y)
        rw [hy', hb, f.2] }⟩

/-- In positive degrees a based map induces a homomorphism of homotopy groups. -/
def basedHomotopyHom (f : X ⟶ Y) (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) X X.base →* HomotopyGroup (Fin (n + 1)) Y Y.base where
  toFun := basedHomotopyMap f (n + 1)
  map_one' := basedHomotopyMap_const f (n + 1)
  map_mul' a b := Quotient.inductionOn₂ a b fun p q =>
    (congrArg (basedHomotopyMap f (n + 1)) (HomotopyGroup.mul_spec (i := 0))).trans <|
      (congrArg Quotient.mk' (GenLoop.ext _ _ fun y => by
        simp only [GenLoop.transAt, GenLoop.copy, GenLoop.mk_apply, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk]
        split_ifs <;> rfl)).trans (HomotopyGroup.mul_spec (i := 0)).symm

/-- The based map of loop spaces that a based map induces. -/
def basedLoopMap (f : X ⟶ Y) : pointedLoops X ⟶ pointedLoops Y :=
  ⟨PointedTower.loopMap f, Path.ext (funext fun _ => f.2)⟩

/-- The identification of `πₙ₊₁(X)` with `πₙ(ΩX)` is natural. -/
theorem toBasedLoops_map (f : X ⟶ Y) (n : ℕ) (x : HomotopyGroup (Fin (n + 1)) X X.base) :
    toBasedLoops Y n (basedHomotopyMap f (n + 1) x) =
      basedHomotopyMap (basedLoopMap f) n (toBasedLoops X n x) := by
  induction x using Quotient.inductionOn with
  | _ γ => rfl

/-- The map `πₙ₊₁(X) → πₙ(ΩX)` is a bijection. -/
theorem toBasedLoops_bijective (X : PointedTop.{u}) (n : ℕ) :
    Function.Bijective (toBasedLoops X n) :=
  Function.bijective_iff_has_inverse.2
    ⟨Quotient.map GenLoop.ofLoops fun _ _ h => GenLoop.ofLoops_homotopic h,
      fun x => Quotient.inductionOn x fun γ => congrArg Quotient.mk' (GenLoop.ofLoops_toLoops γ),
      fun x => Quotient.inductionOn x fun γ => congrArg Quotient.mk' (GenLoop.toLoops_ofLoops γ)⟩

namespace PointedTower

variable (T : ℕᵒᵖ ⥤ PointedTop.{u}) {i j k i' j' i'' j'' : ℕ}

/-- Restricting to the same stage does nothing. -/
theorem restriction_self : restriction T (le_refl i) = 𝟙 _ := T.map_id (op i)

/-- The map from a homotopy fibre to itself is the identity. -/
theorem fiberMap_self (h : j ≤ i) : fiberMap T h h le_rfl le_rfl = 𝟙 _ :=
  Subtype.ext (ContinuousMap.ext fun q => Subtype.ext (Prod.ext
    (congrArg (fun f => f.1 q.1.1) (restriction_self T))
    (ContinuousMap.ext fun t => congrArg (fun f => f.1 (q.1.2 t)) (restriction_self T))))

/-- The maps between the homotopy fibres compose. -/
theorem fiberMap_comp (h : j ≤ i) (h' : j' ≤ i') (h'' : j'' ≤ i'') (hi : i' ≤ i) (hj : j' ≤ j)
    (hi' : i'' ≤ i') (hj' : j'' ≤ j') :
    fiberMap T h h' hi hj ≫ fiberMap T h' h'' hi' hj' =
      fiberMap T h h'' (hi'.trans hi) (hj'.trans hj) :=
  Subtype.ext (ContinuousMap.ext fun q => Subtype.ext (Prod.ext
    (restriction_restriction T hi hi' q.1.1)
    (ContinuousMap.ext fun t => restriction_restriction T hj hj' (q.1.2 t))))

/-- The projections of the homotopy fibres commute with the maps between them. -/
theorem fiberMap_fiberProj (h : j ≤ i) (h' : j' ≤ i') (hi : i' ≤ i) (hj : j' ≤ j) :
    fiberMap T h h' hi hj ≫ fiberProj T h' = fiberProj T h ≫ restriction T hi := rfl

/-- The inclusions of loops in the homotopy fibres commute with the maps between them. -/
theorem ofLoops_fiberMap (h : j ≤ i) (h' : j' ≤ i') (hi : i' ≤ i) (hj : j' ≤ j) :
    ofLoops T h ≫ fiberMap T h h' hi hj = basedLoopMap (restriction T hj) ≫ ofLoops T h' :=
  Subtype.ext (ContinuousMap.ext fun _ => Subtype.ext (Prod.ext (restriction T hi).2 rfl))

/-- An element of `πₙ F(i, j)` that is trivial in `πₙ(Xᵢ)` comes from `πₙ(ΩXⱼ)`. -/
theorem exists_ofLoops_eq (h : j ≤ i) (n : ℕ)
    (a : HomotopyGroup (Fin n) (fiber T h) (fiber T h).base)
    (ha : basedHomotopyMap (fiberProj T h) n a = Quotient.mk' GenLoop.const) :
    ∃ u, basedHomotopyMap (ofLoops T h) n u = a := by
  induction a using Quotient.inductionOn with
  | _ δ =>
    obtain ⟨K⟩ := Quotient.exact ha
    refine ⟨Quotient.mk' (ContinuousMap.MappingFiber.loopOfNullHomotopy (restriction T h).1
      (restriction T h).2 δ K), Eq.symm (Quotient.sound ?_)⟩
    exact ⟨ContinuousMap.MappingFiber.homotopyToLoop (restriction T h).1 (restriction T h).2 δ K⟩

/-- An element of `πₙ(Xᵢ)` that is trivial in `πₙ(Xⱼ)` comes from `πₙ F(i, j)`. -/
theorem exists_fiberProj_eq (h : j ≤ i) (n : ℕ)
    (z : HomotopyGroup (Fin n) (T.obj (op i)) (T.obj (op i)).base)
    (hz : basedHomotopyMap (restriction T h) n z = Quotient.mk' GenLoop.const) :
    ∃ a, basedHomotopyMap (fiberProj T h) n a = z := by
  induction z using Quotient.inductionOn with
  | _ γ =>
    obtain ⟨H⟩ := Quotient.exact hz
    exact ⟨Quotient.mk' (ContinuousMap.MappingFiber.liftGenLoop (restriction T h).1
      (restriction T h).2 γ H), rfl⟩

/-- An element of `πₙ(ΩXⱼ)` that is trivial in `πₙ F(i, j)` comes from `πₙ₊₁(Xᵢ)`. -/
theorem exists_toBasedLoops_eq (h : j ≤ i) (n : ℕ)
    (u : HomotopyGroup (Fin n) (pointedLoops (T.obj (op j))) (pointedLoops (T.obj (op j))).base)
    (hu : basedHomotopyMap (ofLoops T h) n u = Quotient.mk' GenLoop.const) :
    ∃ z, toBasedLoops _ n (basedHomotopyMap (restriction T h) (n + 1) z) = u := by
  induction u using Quotient.inductionOn with
  | _ ω =>
    obtain ⟨L⟩ := Quotient.exact hu
    refine ⟨Quotient.mk' (GenLoop.ofLoops (ContinuousMap.MappingFiber.loopOfFiberNullHomotopy
      (restriction T h).1 (restriction T h).2 ω L)), (toBasedLoops_map _ _ _).trans ?_⟩
    refine (congrArg (basedHomotopyMap (basedLoopMap (restriction T h)) n)
      (congrArg Quotient.mk' (GenLoop.toLoops_ofLoops _))).trans (Quotient.sound ?_)
    exact ⟨ContinuousMap.MappingFiber.loopMapHomotopy (restriction T h).1 (restriction T h).2
      (loopMap (restriction T h)) (fun _ _ => rfl) ω L⟩

/-- An element of `πₙ(ΩXⱼ)` that comes from `πₙ₊₁(Xᵢ)` is trivial in `πₙ F(i, j)`. -/
theorem ofLoops_restriction (h : j ≤ i) (n : ℕ)
    (z : HomotopyGroup (Fin (n + 1)) (T.obj (op i)) (T.obj (op i)).base) :
    basedHomotopyMap (ofLoops T h) n (toBasedLoops _ n
      (basedHomotopyMap (restriction T h) (n + 1) z)) = Quotient.mk' GenLoop.const := by
  induction z using Quotient.inductionOn with
  | _ γ =>
    refine Quotient.sound ?_
    exact ⟨ContinuousMap.MappingFiber.ofLoopMapHomotopy (restriction T h).1 (restriction T h).2
      (loopMap (restriction T h)) (fun _ _ => rfl) (GenLoop.toLoops γ)⟩

/-- The projection of an element of `πₙ F(i, j)` to `πₙ(Xᵢ)` is trivial in `πₙ(Xⱼ)`. -/
theorem restriction_fiberProj (h : j ≤ i) (n : ℕ)
    (a : HomotopyGroup (Fin n) (fiber T h) (fiber T h).base) :
    basedHomotopyMap (restriction T h) n (basedHomotopyMap (fiberProj T h) n a) =
      Quotient.mk' GenLoop.const := by
  induction a using Quotient.inductionOn with
  | _ δ =>
    refine Quotient.sound ?_
    exact ⟨ContinuousMap.MappingFiber.projHomotopy (restriction T h).1 (restriction T h).2 δ⟩

/-- In positive degrees the boundary map is a homomorphism. -/
theorem boundary_mul (h : j ≤ i) (h' : j' ≤ i') (hij : j' ≤ i) (n : ℕ)
    (x y : HomotopyGroup (Fin (n + 2)) (fiber T h) (fiber T h).base) :
    boundary T h h' hij (n + 1) (x * y) =
      boundary T h h' hij (n + 1) x * boundary T h h' hij (n + 1) y :=
  map_mul ((basedHomotopyHom (ofLoops T h') n).comp
    ((HomotopyGroup.loopsEquiv (w := (T.obj (op j')).base) (n + 1)).symm.toMonoidHom.comp
      (basedHomotopyHom (fiberProj T h ≫ restriction T hij) (n + 1)))) x y

/-- The boundary in one homotopy fibre determines the boundary in the fibres below it. -/
theorem fiberMap_boundary (h : j ≤ i) (h' : j' ≤ i') (hij : j' ≤ i) (h'' : j'' ≤ i'')
    (hi : i'' ≤ i') (hj : j'' ≤ j') (n : ℕ)
    (x : HomotopyGroup (Fin (n + 1)) (fiber T h) (fiber T h).base) :
    basedHomotopyMap (fiberMap T h' h'' hi hj) n (boundary T h h' hij n x) =
      boundary T h h'' (hj.trans hij) n x := by
  rw [← boundary_fiberMap T h h' hij h h'' (hj.trans hij) le_rfl le_rfl, fiberMap_self,
    basedHomotopyMap_id]

/-- The boundary of an element of `πₙ₊₁ F(i, j)` in `πₙ F(i', j')` is trivial for `j' ≤ j`. -/
theorem boundary_eq_const (h : j ≤ i) (h' : j' ≤ i') (hj : j' ≤ j) (n : ℕ)
    (x : HomotopyGroup (Fin (n + 1)) (fiber T h) (fiber T h).base) :
    boundary T h h' (hj.trans h) n x = Quotient.mk' GenLoop.const := by
  have e : restriction T (hj.trans h) = restriction T h ≫ restriction T hj :=
    T.map_comp (homOfLE h).op (homOfLE hj).op
  rw [boundary, e, basedHomotopyMap_comp, basedHomotopyMap_comp, restriction_fiberProj,
    basedHomotopyMap_const]
  exact basedHomotopyMap_const (ofLoops T h') n

/-- An element of `πₙ₊₁ F(j, k)` whose boundary in `πₙ F(i, j)` is trivial comes from
`πₙ₊₁ F(i, k)`. -/
theorem exists_fiberMap_eq (h : k ≤ j) (h' : j ≤ i) (n : ℕ)
    (y : HomotopyGroup (Fin (n + 1)) (fiber T h) (fiber T h).base)
    (hy : boundary T h h' le_rfl n y = Quotient.mk' GenLoop.const) :
    ∃ w, basedHomotopyMap (fiberMap T (h.trans h') h h' le_rfl) (n + 1) w = y := by
  obtain ⟨z, hz⟩ := exists_toBasedLoops_eq T h' n _ hy
  replace hz := (toBasedLoops_bijective _ n).1 hz
  rw [restriction_self, Category.comp_id] at hz
  obtain ⟨w, hw⟩ := exists_fiberProj_eq T (h.trans h') (n + 1) z (by
    have e : restriction T (h.trans h') = restriction T h' ≫ restriction T h :=
      T.map_comp (homOfLE h').op (homOfLE h).op
    rw [e, basedHomotopyMap_comp, hz, restriction_fiberProj])
  set f := fiberMap T (h.trans h') h h' le_rfl
  have hp : basedHomotopyHom (fiberProj T h) n ((basedHomotopyHom f n w)⁻¹ * y) = 1 := by
    rw [map_mul, map_inv, inv_mul_eq_one]
    refine (basedHomotopyMap_comp f (fiberProj T h) (n + 1) w).symm.trans ?_
    rw [fiberMap_fiberProj, basedHomotopyMap_comp, hw, hz]
    rfl
  obtain ⟨u, hu⟩ := exists_ofLoops_eq T h (n + 1) _ hp
  have hv : basedHomotopyHom f n (basedHomotopyMap (ofLoops T (h.trans h')) (n + 1) u) =
      (basedHomotopyHom f n w)⁻¹ * y := by
    refine (basedHomotopyMap_comp (ofLoops T (h.trans h')) f (n + 1) u).symm.trans ?_
    rw [ofLoops_fiberMap, restriction_self]
    exact hu
  exact ⟨w * basedHomotopyMap (ofLoops T (h.trans h')) (n + 1) u,
    (map_mul (basedHomotopyHom f n) _ _).trans (by rw [hv, mul_inv_cancel_left])⟩

/-- An element of `πₙ₊₁ F(i, j)` that is trivial in `πₙ₊₁ F(i, k)` is the boundary of an element of
`πₙ₊₂ F(j, k)`. -/
theorem exists_boundary_eq (h : k ≤ j) (h' : j ≤ i) (n : ℕ)
    (a : HomotopyGroup (Fin (n + 1)) (fiber T h') (fiber T h').base)
    (ha : basedHomotopyMap (fiberMap T h' (h.trans h') le_rfl h) (n + 1) a =
      Quotient.mk' GenLoop.const) :
    ∃ v, boundary T h h' le_rfl (n + 1) v = a := by
  obtain ⟨u, rfl⟩ := exists_ofLoops_eq T h' (n + 1) a (by
    have e := congrArg (basedHomotopyMap (fiberProj T (h.trans h')) (n + 1)) ha
    rw [← basedHomotopyMap_comp, fiberMap_fiberProj, restriction_self, Category.comp_id,
      basedHomotopyMap_const] at e
    exact e)
  obtain ⟨w, rfl⟩ := (toBasedLoops_bijective _ (n + 1)).2 u
  rw [← basedHomotopyMap_comp, ofLoops_fiberMap, basedHomotopyMap_comp, ← toBasedLoops_map] at ha
  obtain ⟨z, hz⟩ := exists_toBasedLoops_eq T (h.trans h') (n + 1) _ ha
  replace hz := (toBasedLoops_bijective _ (n + 1)).1 hz
  set z' := basedHomotopyHom (restriction T h') (n + 1) z
  obtain ⟨v, hv⟩ := exists_fiberProj_eq T h (n + 2) (w * z'⁻¹) (by
    refine (map_mul (basedHomotopyHom (restriction T h) (n + 1)) w z'⁻¹).trans ?_
    rw [map_inv]
    refine mul_inv_eq_one.2 (hz.symm.trans ?_)
    have e : restriction T (h.trans h') = restriction T h' ≫ restriction T h :=
      T.map_comp (homOfLE h').op (homOfLE h).op
    rw [e, basedHomotopyMap_comp]
    rfl)
  refine ⟨v, ?_⟩
  rw [boundary, restriction_self, Category.comp_id, hv]
  let ψ := (basedHomotopyHom (ofLoops T h') n).comp
    (HomotopyGroup.loopsEquiv (w := (T.obj (op j)).base) (n + 1)).symm.toMonoidHom
  change ψ (w * z'⁻¹) = ψ w
  rw [map_mul, map_inv, show ψ z' = 1 from ofLoops_restriction T h' (n + 1) z, inv_one, mul_one]

end PointedTower

end ComplementaryLemmas
