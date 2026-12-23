import Canon.AlgebraicTopology.HomologyTheory.Reduced

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace WellPointedTopCat

namespace ReducedSanity

/-- The one-point based space `∗`, nondegenerately based. -/
def pointWellPointed : WellPointedTopCat.{u} :=
  ⟨Under.mk (𝟙 (TopCat.of PUnit.{u + 1})), fun _ _ φ H hH ↦
    ⟨H, fun x ↦ (hH x).trans (congrArg φ (Subsingleton.elim (α := PUnit.{u + 1}) _ _)),
      fun a t ↦ congrArg (fun p ↦ H (p, t)) (Subsingleton.elim (α := PUnit.{u + 1}) _ a)⟩⟩

/-- The empty family of nondegenerately based spaces. -/
def emptyFamily : PEmpty.{u + 1} → WellPointedTopCat.{u} := PEmpty.elim

/-- The empty wedge: the point, with no inclusions. -/
def emptyCofan : Cofan fun i ↦ (emptyFamily.{u} i).obj :=
  Cofan.mk pointWellPointed.obj fun i ↦ i.elim

/-- The point is the coproduct of the empty family of based spaces (it is initial). -/
def emptyCofanIsColimit : IsColimit emptyCofan.{u} :=
  Cofan.IsColimit.mk _ (fun t ↦ Under.mkIdInitial.to t.pt) (fun _ j ↦ j.elim)
    (fun _ _ _ ↦ Under.mkIdInitial.hom_ext _ _)

/-- The constant functor at the zero group takes values in subsingletons. -/
instance constZero_subsingleton {J : Type*} [Category J] (X : J) :
    Subsingleton (((Functor.const J).obj (AddCommGrpCat.of PUnit.{u + 1})).obj X) :=
  inferInstanceAs (Subsingleton PUnit)

end ReducedSanity

open ReducedSanity

namespace ReducedHomologyTheory

/-- Degenerate case: a reduced homology theory vanishes on the one-point space, `Ẽ_q(∗) = 0`. -/
theorem subsingleton_point (T : ReducedHomologyTheory.{u}) (q : ℤ) :
    Subsingleton ((T.E q).obj pointWellPointed) := by
  have h := T.additive q emptyFamily emptyCofan emptyCofanIsColimit pointWellPointed.property
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := h.2 a
  obtain ⟨y, rfl⟩ := h.2 b
  rw [Subsingleton.elim x y]

/-- Inhabitant: the zero theory, built here, is a reduced homology theory (no dimension
axiom is imposed). -/
theorem exists_subsingleton :
    ∃ T : ReducedHomologyTheory.{u}, ∀ q X, Subsingleton ((T.E q).obj X) :=
  ⟨{ E _ := (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})
     homotopy := by intros; rfl
     exact := by
       intros
       exact fun _ ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩
     σ _ _ _ := Iso.refl _
     σ_natural := by intros; ext; exact Subsingleton.elim _ _
     additive := by
       intros
       exact ⟨fun _ _ _ ↦ DFinsupp.ext fun _ ↦ Subsingleton.elim _ _,
         fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
     weakEquiv := by intros; exact inferInstanceAs (IsIso (𝟙 _)) },
    fun _ _ ↦ by exact inferInstanceAs (Subsingleton PUnit)⟩

variable (T : ReducedHomologyTheory.{u})
  (hS : ∀ n, IsWellPointed ((PointedTopCat.iteratedSuspension.{u} n).obj
    PointedTopCat.sphereZeroPlus).pt)
  (e : (T.E 0).obj ⟨_, hS 0⟩ ≃+ ℤ)

/-- The dimension-axiom identification sends `i₀` to `1`. -/
theorem sphereGenerator_zero : e (T.sphereGenerator hS e 0) = 1 :=
  e.apply_symm_apply 1

/-- `iₙ` generates `H̃ₙ(Sⁿ)` for every `n` (for `n = 0` this is `⟨i₀⟩ = H̃₀(S⁰) ≅ ℤ`). -/
theorem zmultiples_sphereGenerator (n : ℕ) :
    AddSubgroup.zmultiples (T.sphereGenerator hS e n) = ⊤ := by
  induction n with
  | zero =>
    refine eq_top_iff.2 fun y _ ↦ AddSubgroup.mem_zmultiples_iff.2 ⟨e y, ?_⟩
    change e y • e.symm 1 = y
    rw [← map_zsmul]
    simp
  | succ n ih =>
    let φ := (T.σ n ⟨_, hS n⟩ (hS (n + 1))).addCommGroupIsoToAddEquiv
    refine eq_top_iff.2 fun y _ ↦ AddSubgroup.mem_zmultiples_iff.2 ?_
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((eq_top_iff.1 ih) (AddSubgroup.mem_top
      (φ.symm y)))
    refine ⟨k, ?_⟩
    change k • φ (T.sphereGenerator hS e n) = y
    rw [← map_zsmul, hk]
    exact φ.apply_symm_apply y

/-- The defining requirement `Σiₙ = iₙ₊₁`. -/
theorem σ_sphereGenerator (n : ℕ) :
    (T.σ n ⟨_, hS n⟩ (hS (n + 1))).hom.hom (T.sphereGenerator hS e n) =
      T.sphereGenerator hS e (n + 1) :=
  rfl

/-- Negating the identification `H̃₀(S⁰) ≅ ℤ` negates every generator: `iₙ(−e) = −iₙ(e)`. -/
theorem sphereGenerator_neg (n : ℕ) :
    T.sphereGenerator hS (e.trans (AddEquiv.neg ℤ)) n = -T.sphereGenerator hS e n := by
  induction n with
  | zero =>
    change e.symm (-1) = -e.symm 1
    exact map_neg e.symm 1
  | succ n ih =>
    change (T.σ n ⟨_, hS n⟩ (hS (n + 1))).hom.hom (T.sphereGenerator hS _ n) =
      -(T.σ n ⟨_, hS n⟩ (hS (n + 1))).hom.hom (T.sphereGenerator hS e n)
    rw [ih, map_neg]

end ReducedHomologyTheory

namespace ReducedCohomologyTheory

/-- Degenerate case: a reduced cohomology theory vanishes on the one-point space, `Ẽ^q(∗) = 0`. -/
theorem subsingleton_point (T : ReducedCohomologyTheory.{u}) (q : ℤ) :
    Subsingleton ((T.E q).obj (op pointWellPointed)) :=
  ⟨fun _ _ ↦ (T.additive q emptyFamily emptyCofan emptyCofanIsColimit
    pointWellPointed.property).1 (funext fun i ↦ i.elim)⟩

/-- Inhabitant: the zero theory, built here, is a reduced cohomology theory (no dimension
axiom is imposed). -/
theorem exists_subsingleton :
    ∃ T : ReducedCohomologyTheory.{u}, ∀ q X, Subsingleton ((T.E q).obj X) :=
  ⟨{ E _ := (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})
     homotopy := by intros; rfl
     exact := by
       intros
       exact fun _ ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩
     σ _ _ _ := Iso.refl _
     σ_natural := by intros; ext; exact Subsingleton.elim _ _
     additive := by
       intros
       exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, funext fun _ ↦ Subsingleton.elim _ _⟩⟩
     weakEquiv := by intros; exact inferInstanceAs (IsIso (𝟙 _)) },
    fun _ _ ↦ by exact inferInstanceAs (Subsingleton PUnit)⟩

end ReducedCohomologyTheory

end WellPointedTopCat
