import Canon.AlgebraicTopology.Quasicategory.CommMon
import Mathlib.Data.ZMod.Basic

/-!
# The minimal model of `K(ℤ/2, 2)` and its products

`CommMonSanity.eilenbergMacLaneTwo` is the simplicial set of normalised `ℤ/2`-valued 2-cocycles
of the simplices. It has one vertex and one edge, so its homotopy category is the point and every
cone in it is a limit cone (`eilenbergMacLaneTwo.nonempty_isLimit`). It is not contractible: its
complex of endofunctors carries a degree with values in `ℤ/2`, constant along edges
(`eilenbergMacLaneTwo.deg_δ`), which is `1` on the identity and `0` on the constant map. Hence no
cone over the empty diagram is a product cone in the sense of `SSet.IsProductCone`
(`eilenbergMacLaneTwo.not_isProductCone`): the clause "for every `K`" of that definition is read
at `K = K(ℤ/2, 2)`.

The tests that use these facts are in `CommMon/Sanity.lean`.
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet TypeCat SimplicialObject.Truncated

namespace CommMonSanity

/-- The minimal simplicial model of `K(ℤ/2, 2)`. An `n`-simplex is a normalised 2-cocycle of
`Δⁿ` with values in `ℤ/2`: a function of three vertices that vanishes unless they increase
strictly, and whose coboundary vanishes on every chain of four vertices. A simplicial operator
acts by substitution. -/
def eilenbergMacLaneTwo : SSet.{0} where
  obj n := {f : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → ZMod 2 //
    (∀ a b c, ¬ (a < b ∧ b < c) → f a b c = 0) ∧
      ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → f b c d + f a c d + f a b d + f a b c = 0}
  map {m n} α := ↾fun f => ⟨fun a b c => f.1 (α.unop.toOrderHom a) (α.unop.toOrderHom b)
      (α.unop.toOrderHom c),
    fun a b c h => f.2.1 _ _ _ fun h' => h
      ⟨lt_of_not_ge fun hba => not_le_of_gt h'.1 (α.unop.toOrderHom.monotone hba),
        lt_of_not_ge fun hcb => not_le_of_gt h'.2 (α.unop.toOrderHom.monotone hcb)⟩,
    fun a b c d hab hbc hcd => f.2.2 _ _ _ _ (α.unop.toOrderHom.monotone hab)
      (α.unop.toOrderHom.monotone hbc) (α.unop.toOrderHom.monotone hcd)⟩

namespace eilenbergMacLaneTwo

/-- The value of a 2-simplex of `K(ℤ/2, 2)`: its cocycle on the triangle `0 < 1 < 2`. -/
def w (f : eilenbergMacLaneTwo _⦋2⦌) : ZMod 2 := f.1 0 1 2

/-- The zero cocycle, the degenerate simplex of each dimension. -/
def zero (n : SimplexCategoryᵒᵖ) : eilenbergMacLaneTwo.obj n :=
  ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => by simp⟩

/-- The constant map at the vertex of `K(ℤ/2, 2)`. -/
def zeroHom (K : SSet.{0}) : K ⟶ eilenbergMacLaneTwo where
  app n := ↾fun _ => zero n

/-- The fundamental 2-simplex of `K(ℤ/2, 2)`: the cocycle with value `1` on `0 < 1 < 2`. -/
def s : eilenbergMacLaneTwo _⦋2⦌ := ⟨fun a b c => if a < b ∧ b < c then 1 else 0,
  fun a b c h => if_neg h, by decide⟩

theorem w_s : w s = 1 := by decide

theorem w_zero : w (zero _) = 0 := rfl

theorem eq_zero_of_len_le_one {n : SimplexCategoryᵒᵖ} (h : n.unop.len ≤ 1)
    (f : eilenbergMacLaneTwo.obj n) : f = zero n := by
  refine Subtype.ext (funext fun a => funext fun b => funext fun c => f.2.1 a b c ?_)
  rintro ⟨h1, h2⟩
  have := c.2
  have h1' : a.val < b.val := h1
  have h2' : b.val < c.val := h2
  omega

instance : Unique (eilenbergMacLaneTwo _⦋0⦌) := ⟨⟨zero _⟩, eq_zero_of_len_le_one (by decide)⟩

instance : Subsingleton (eilenbergMacLaneTwo _⦋1⦌) :=
  ⟨fun f g => (eq_zero_of_len_le_one (by decide) f).trans
    (eq_zero_of_len_le_one (by decide) g).symm⟩

/-- The cocycle condition: the values of the four faces of a 3-simplex add up to zero. -/
theorem w_cocycle (t : eilenbergMacLaneTwo _⦋3⦌) :
    w (eilenbergMacLaneTwo.δ 0 t) + w (eilenbergMacLaneTwo.δ 1 t) +
      w (eilenbergMacLaneTwo.δ 2 t) + w (eilenbergMacLaneTwo.δ 3 t) = 0 :=
  t.2.2 0 1 2 3 (by decide) (by decide) (by decide)

/-- The faces of the degeneracies of the fundamental 2-simplex. -/
theorem δ_σ_s (i : Fin 4) (j : Fin 3) :
    eilenbergMacLaneTwo.δ i (eilenbergMacLaneTwo.σ j s) =
      if i = j.castSucc ∨ i = j.succ then s else zero _ := by
  fin_cases i <;> fin_cases j <;> exact Subtype.ext (by decide)

variable (E : ((ihom eilenbergMacLaneTwo).obj eilenbergMacLaneTwo) _⦋1⦌)

/-- The value of an edge of the complex of endofunctors of `K(ℤ/2, 2)` on a 2-simplex of the
prism `K(ℤ/2, 2) × Δ¹`, given by a 2-simplex `y` of `Δ¹` and a 2-simplex `k`. -/
def val (y : ⦋2⦌ ⟶ ⦋1⦌) (k : eilenbergMacLaneTwo _⦋2⦌) : ZMod 2 := w (E.app (op ⦋2⦌) y.op k)

theorem app_δ (a : ⦋3⦌ ⟶ ⦋1⦌) (k : eilenbergMacLaneTwo _⦋3⦌) (i : Fin 4) :
    w (eilenbergMacLaneTwo.δ i (E.app (op ⦋3⦌) a.op k)) =
      val E (SimplexCategory.δ i ≫ a) (eilenbergMacLaneTwo.δ i k) :=
  congrArg w (ConcreteCategory.congr_hom (E.naturality (SimplexCategory.δ i).op a.op) k).symm

theorem val_σ_zero (k : Fin 2) : val E (SimplexCategory.σ k) (zero _) = 0 := by
  have h : E.app (op ⦋2⦌) (SimplexCategory.σ k).op (zero (op ⦋2⦌)) =
      eilenbergMacLaneTwo.map (SimplexCategory.σ k).op
        (E.app (op ⦋1⦌) (𝟙 (op ⦋1⦌)) (zero (op ⦋1⦌))) :=
    ConcreteCategory.congr_hom (E.naturality (SimplexCategory.σ k).op (𝟙 (op ⦋1⦌)))
      (zero (op ⦋1⦌))
  rw [val, h, Subsingleton.elim (E.app (op ⦋1⦌) (𝟙 (op ⦋1⦌)) (zero (op ⦋1⦌))) (zero _)]
  rfl

theorem δ_comp_σ_two_σ_one (i : Fin 4) :
    SimplexCategory.δ i ≫ SimplexCategory.σ 2 ≫ SimplexCategory.σ (1 : Fin 2) =
      if i = 0 then SimplexCategory.const ⦋2⦌ ⦋1⦌ 1 else SimplexCategory.σ 1 := by
  fin_cases i <;> (ext x; fin_cases x <;> rfl)

theorem δ_comp_σ_two_σ_zero (i : Fin 4) :
    SimplexCategory.δ i ≫ SimplexCategory.σ 2 ≫ SimplexCategory.σ (0 : Fin 2) =
      if i ≤ 1 then SimplexCategory.σ 1 else SimplexCategory.σ 0 := by
  fin_cases i <;> (ext x; fin_cases x <;> rfl)

theorem δ_comp_σ_zero_σ_zero (i : Fin 4) :
    SimplexCategory.δ i ≫ SimplexCategory.σ 0 ≫ SimplexCategory.σ (0 : Fin 2) =
      if i = 3 then SimplexCategory.const ⦋2⦌ ⦋1⦌ 0 else SimplexCategory.σ 0 := by
  fin_cases i <;> (ext x; fin_cases x <;> rfl)

/-- An edge of the complex of endofunctors takes the same value on the two ends of the prism over
the fundamental 2-simplex: the three 3-simplices of the prism `Δ² × Δ¹` are cocycles. -/
theorem val_const_eq :
    val E (SimplexCategory.const ⦋2⦌ ⦋1⦌ 0) s = val E (SimplexCategory.const ⦋2⦌ ⦋1⦌ 1) s := by
  have h0 := w_cocycle (E.app (op ⦋3⦌)
    (SimplexCategory.σ 2 ≫ SimplexCategory.σ (1 : Fin 2)).op (eilenbergMacLaneTwo.σ 0 s))
  have h1 := w_cocycle (E.app (op ⦋3⦌)
    (SimplexCategory.σ 2 ≫ SimplexCategory.σ (0 : Fin 2)).op (eilenbergMacLaneTwo.σ 1 s))
  have h2 := w_cocycle (E.app (op ⦋3⦌)
    (SimplexCategory.σ 0 ≫ SimplexCategory.σ (0 : Fin 2)).op (eilenbergMacLaneTwo.σ 2 s))
  simp only [app_δ, δ_comp_σ_two_σ_one, δ_comp_σ_two_σ_zero, δ_comp_σ_zero_σ_zero, δ_σ_s,
    Fin.reduceEq, Fin.reduceLE, Fin.reduceCastSucc, Fin.reduceSucc, ↓reduceIte, or_true,
    or_false, or_self, Fin.isValue, val_σ_zero, add_zero, zero_add] at h0 h1 h2
  have key : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact (key _ _ h2).symm.trans ((key _ _ h1).symm.trans (key _ _ h0).symm)

/-- The degree of an endofunctor of `K(ℤ/2, 2)`, a vertex of the complex of endofunctors: its
value on the fundamental 2-simplex. -/
def deg (F : ((ihom eilenbergMacLaneTwo).obj eilenbergMacLaneTwo) _⦋0⦌) : ZMod 2 :=
  w (F.app (op ⦋2⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op s)

/-- The two ends of an edge of the complex of endofunctors have the same degree. -/
theorem deg_δ : deg (((ihom eilenbergMacLaneTwo).obj eilenbergMacLaneTwo).δ 1 E) =
    deg (((ihom eilenbergMacLaneTwo).obj eilenbergMacLaneTwo).δ 0 E) :=
  val_const_eq E

/-- The degree, as a functor on the homotopy category of the complex of endofunctors. -/
def degFunctor :
    hoFunctor.obj ((ihom eilenbergMacLaneTwo).obj eilenbergMacLaneTwo) ⥤ Discrete (ZMod 2) :=
  Truncated.HomotopyCategory.lift
    (V := (truncation 2).obj ((ihom eilenbergMacLaneTwo).obj eilenbergMacLaneTwo))
    (fun F => Discrete.mk (deg F))
    (fun e => eqToHom (congrArg Discrete.mk
      ((congrArg deg e.src_eq).symm.trans ((deg_δ e.edge).trans (congrArg deg e.tgt_eq)))))
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)

/-- The identity functor, as a vertex of the complex of endofunctors. -/
def idVertex : ((ihom eilenbergMacLaneTwo).obj eilenbergMacLaneTwo) _⦋0⦌ :=
  yonedaEquiv (curry (fst eilenbergMacLaneTwo Δ[0]))

theorem deg_idVertex : deg idVertex = 1 := by decide

theorem deg_const (x : eilenbergMacLaneTwo _⦋0⦌) :
    deg ((curry (snd eilenbergMacLaneTwo eilenbergMacLaneTwo)).app (op ⦋0⦌) x) = 0 :=
  x.2.1 _ _ _ (by decide)

/-- No cone over the empty diagram in the homotopy category of `K(ℤ/2, 2)` is a product cone:
`K(ℤ/2, 2)` has no terminal object, since its identity functor is not homotopic to a constant
one. -/
theorem not_isProductCone {D : Discrete (Fin 0) ⥤ hoFunctor.obj eilenbergMacLaneTwo}
    (c : Cone D) : ¬ IsProductCone c := by
  intro h
  obtain ⟨hl⟩ := h eilenbergMacLaneTwo
  let G := (hoFunctor.map (curry (snd eilenbergMacLaneTwo eilenbergMacLaneTwo))).toFunctor
  let t : Cone (D ⋙ G) :=
    { pt := Truncated.HomotopyCategory.mk idVertex
      π := { app := fun j => j.as.elim0, naturality := fun j => j.as.elim0 } }
  have h1 := Discrete.eq_of_hom (degFunctor.map (hl.lift t))
  obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective c.pt
  have h2 : (degFunctor.obj (G.mapCone c).pt).as =
      deg ((curry (snd eilenbergMacLaneTwo eilenbergMacLaneTwo)).app (op ⦋0⦌) x) := by
    change (degFunctor.obj (G.obj c.pt)).as = _
    rw [← hx]
    rfl
  exact absurd (deg_idVertex.symm.trans ((h1.trans h2).trans (deg_const x))) (by decide)

instance : Unique (((truncation 2).obj eilenbergMacLaneTwo) _⦋0⦌₂) :=
  inferInstanceAs (Unique (eilenbergMacLaneTwo _⦋0⦌))

instance : Subsingleton (((truncation 2).obj eilenbergMacLaneTwo) _⦋1⦌₂) :=
  inferInstanceAs (Subsingleton (eilenbergMacLaneTwo _⦋1⦌))

/-- Every cone in the homotopy category of `K(ℤ/2, 2)`, the category with one object and one
morphism, is a limit cone. -/
theorem nonempty_isLimit {J : Type*} [Category J] {D : J ⥤ hoFunctor.obj eilenbergMacLaneTwo}
    (c : Cone D) : Nonempty (IsLimit c) :=
  have : Subsingleton (hoFunctor.obj eilenbergMacLaneTwo) :=
    inferInstanceAs (Subsingleton ((truncation 2).obj eilenbergMacLaneTwo).HomotopyCategory)
  have (a b : hoFunctor.obj eilenbergMacLaneTwo) : Subsingleton (a ⟶ b) :=
    Truncated.HomotopyCategory.subsingleton_hom ((truncation 2).obj eilenbergMacLaneTwo) a b
  ⟨{ lift := fun _ => eqToHom (Subsingleton.elim _ _)
     fac := fun _ _ => Subsingleton.elim _ _
     uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩

end eilenbergMacLaneTwo

end CommMonSanity
