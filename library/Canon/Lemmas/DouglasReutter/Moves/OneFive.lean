/-
The identity of the move exchanging one 4-simplex for five.
-/
import Canon.Lemmas.DouglasReutter.Moves.TwoFour

/-!
# The identity of the (1,5) move

Lemma 4.3.6 of Douglas and Reutter.  Four of the five symbols make a side of the (2,4) move,
and of the two symbols that this leaves over the vertex `4` the one of `01345` cancels, so that a
number remains: the sum, over the labels of the edges and triangles between `0`, `3`, `4`, `5`
through `4`, of the dimension of the space of the tetrahedron `0345`.

* `DouglasReutter.Moves.vertexSum`: that number.
* `DouglasReutter.Moves.IsBalanced`: it is the dimension of the 2-category times that of the
  triangle `035`.
* `DouglasReutter.Moves.identityOneFive_of`: the identity, from the (2,4) identity, the
  cancellation and the balance.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P)

/-- The weighted number of the labels through a new vertex `4` over the triangle `035`, each
counted by the dimension of the space of the tetrahedron `0345`. -/
noncomputable def vertexSum {o03 o35 o05 : B} (t035 : M.tensorObj o03 o35 ⟶ o05)
    (E04 E34 E45 : ObjectFamily B)
    (R034 : ∀ i04 i34, HomFamily (M.tensorObj o03 (E34.obj i34)) (E04.obj i04))
    (R045 : ∀ i04 i45, HomFamily (M.tensorObj (E04.obj i04) (E45.obj i45)) o05)
    (R345 : ∀ i34 i45, HomFamily (M.tensorObj (E34.obj i34) (E45.obj i45)) o35) : k :=
  ∑ i04, (h.simpleDim S ⟨E04.obj i04, E04.isSimple _⟩)⁻¹ *
  ∑ i34, (h.simpleDim S ⟨E34.obj i34, E34.isSimple _⟩)⁻¹ *
  ∑ i45, (h.simpleDim S ⟨E45.obj i45, E45.isSimple _⟩)⁻¹ *
  ∑ j034, h.dim S ((R034 i04 i34).hom j034) *
  ∑ j045, h.dim S ((R045 i04 i45).hom j045) *
  ∑ j345, h.dim S ((R345 i34 i45).hom j345) *
    (Module.finrank k (assocLeft M ((R034 i04 i34).hom j034) ((R045 i04 i45).hom j045) ⟶
      assocRight M ((R345 i34 i45).hom j345) t035) : k)

/-- The number at a new vertex is the dimension of the 2-category times that of the triangle
(Appendix B of the source). -/
def IsBalanced : Prop :=
  ∀ {o03 o35 o05 : B} (_ : IsSimple o03) (_ : IsSimple o35) (_ : IsSimple o05)
    (t035 : M.tensorObj o03 o35 ⟶ o05) (_ : Simple t035) (E04 E34 E45 : ObjectFamily B)
    (R034 : ∀ i04 i34, HomFamily (M.tensorObj o03 (E34.obj i34)) (E04.obj i04))
    (R045 : ∀ i04 i45, HomFamily (M.tensorObj (E04.obj i04) (E45.obj i45)) o05)
    (R345 : ∀ i34 i45, HomFamily (M.tensorObj (E34.obj i34) (E45.obj i45)) o35),
    vertexSum h S t035 E04 E34 E45 R034 R045 R345 = Bicategory.dim B k * h.dim S t035

section Reorder

variable {α I₁ I₂ I₃ I₄ I₅ I₆ I₇ I₈ I₉ I₀ : Type*} [Fintype α] [Fintype I₁] [Fintype I₂]
  [Fintype I₃] [Fintype I₄] [Fintype I₅] [Fintype I₆] [Fintype I₇] [Fintype I₈] [Fintype I₉]
  [Fintype I₀]

omit [IsAlgClosed k] in
/-- A weighted sum is taken inside four sums and past a factor. -/
theorem sum_mul_four_comm (w : α → k) (N : I₁ → I₂ → I₃ → I₄ → k)
    (F : α → I₁ → I₂ → I₃ → I₄ → k) :
    ∑ a, w a * ∑ p, ∑ q, ∑ r, ∑ s, N p q r s * F a p q r s =
      ∑ p, ∑ q, ∑ r, ∑ s, N p q r s * ∑ a, w a * F a p q r s := by
  simp only [Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => ?_)
  refine (sum_comm_three _).trans ?_
  simp only [mul_left_comm]

omit [IsAlgClosed k] in
/-- A weighted sum is taken inside two sums and past a factor. -/
theorem sum_mul_two_comm (w : α → k) (Q : I₂ → k) (Z : α → I₁ → I₂ → k) :
    ∑ a, w a * ∑ t, ∑ l, Q l * Z a t l = ∑ t, ∑ l, Q l * ∑ a, w a * Z a t l := by
  simp only [Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => ?_)
  refine Finset.sum_comm.trans ?_
  simp only [mul_left_comm]

omit [IsAlgClosed k] in
/-- Ten weighted sums are reordered. -/
theorem sum_mul_ten_reorder (v₁ : I₁ → k) (v₂ : I₂ → k) (v₃ : I₃ → k) (v₄ : I₄ → k) (v₅ : I₅ → k)
    (v₆ : I₆ → k) (v₇ : I₇ → k) (v₈ : I₈ → k) (v₉ : I₉ → k) (v₀ : I₀ → k)
    (G : I₁ → I₂ → I₃ → I₄ → I₅ → I₆ → I₇ → I₈ → I₉ → I₀ → k) :
    ∑ x₁, v₁ x₁ * ∑ x₂, v₂ x₂ * ∑ x₃, v₃ x₃ * ∑ x₄, v₄ x₄ * ∑ x₅, v₅ x₅ * ∑ x₆, v₆ x₆ *
      ∑ x₇, v₇ x₇ * ∑ x₈, v₈ x₈ * ∑ x₉, v₉ x₉ * ∑ x₀, v₀ x₀ *
        G x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ =
    ∑ x₃, v₃ x₃ * ∑ x₄, v₄ x₄ * ∑ x₀, v₀ x₀ * ∑ x₁, v₁ x₁ * ∑ x₆, v₆ x₆ * ∑ x₇, v₇ x₇ *
      ∑ x₂, v₂ x₂ * ∑ x₅, v₅ x₅ * ∑ x₈, v₈ x₈ * ∑ x₉, v₉ x₉ *
        G x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ := by
  simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀⟩ => ⟨x₃, x₄, x₀, x₁, x₆, x₇, x₂, x₅, x₈, x₉⟩,
      fun ⟨x₃, x₄, x₀, x₁, x₆, x₇, x₂, x₅, x₈, x₉⟩ => ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀⟩,
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => ?_
  simp only [Equiv.coe_fn_mk]
  ring

omit [IsAlgClosed k] in
/-- Ten sums are reordered, with a factor in four of the indices taken out. -/
theorem sum_ten_reorder (N : I₂ → I₃ → I₆ → I₉ → k)
    (X Y : I₁ → I₂ → I₃ → I₄ → I₅ → I₆ → I₇ → I₈ → I₉ → I₀ → k)
    (hX : ∀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₀,
      X y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₀ = N y₂ y₃ y₆ y₉ * Y y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₀) :
    ∑ y₁, ∑ y₂, ∑ y₃, ∑ y₄, ∑ y₅, ∑ y₆, ∑ y₇, ∑ y₈, ∑ y₉, ∑ y₀,
        X y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₀ =
      ∑ y₆, ∑ y₂, ∑ y₃, ∑ y₉, N y₂ y₃ y₆ y₉ *
        ∑ y₁, ∑ y₄, ∑ y₅, ∑ y₇, ∑ y₈, ∑ y₀, Y y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₀ := by
  simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, y₀⟩ => ⟨y₆, y₂, y₃, y₉, y₁, y₄, y₅, y₇, y₈, y₀⟩,
      fun ⟨y₆, y₂, y₃, y₉, y₁, y₄, y₅, y₇, y₈, y₀⟩ => ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, y₀⟩,
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => hX _ _ _ _ _ _ _ _ _ _

end Reorder

section Sums

variable {A B' C D E : Type*} [Fintype A] [Fintype B'] [Fintype C] [Fintype D] [Fintype E]
  {J₁ : A → B' → Type*} {J₂ : A → C → Type*} {J₃ : A → D → Type*} {J₄ : A → E → Type*}
  {J₅ : B' → C → Type*} {J₆ : B' → D → Type*} {J₇ : B' → E → Type*} {J₈ : C → D → Type*}
  {J₉ : C → E → Type*} {J₀ : D → E → Type*} [∀ a b, Fintype (J₁ a b)] [∀ a c, Fintype (J₂ a c)]
  [∀ a d, Fintype (J₃ a d)] [∀ a e, Fintype (J₄ a e)] [∀ b c, Fintype (J₅ b c)]
  [∀ b d, Fintype (J₆ b d)] [∀ b e, Fintype (J₇ b e)] [∀ c d, Fintype (J₈ c d)]
  [∀ c e, Fintype (J₉ c e)] [∀ d e, Fintype (J₀ d e)]

omit [IsAlgClosed k] in
/-- The sums of the side with five simplices, with the four symbols of the (2,4) move inside. -/
theorem sum_fiveSimplices
    {T₁ : ∀ a b c, J₁ a b → J₂ a c → J₅ b c → Type*}
    {T₂ : ∀ a b d, J₁ a b → J₃ a d → J₆ b d → Type*}
    {T₃ : ∀ a b e, J₁ a b → J₄ a e → J₇ b e → Type*}
    {T₄ : ∀ a c d, J₂ a c → J₃ a d → J₈ c d → Type*}
    {T₅ : ∀ a c e, J₂ a c → J₄ a e → J₉ c e → Type*}
    {T₆ : ∀ a d e, J₃ a d → J₄ a e → J₀ d e → Type*}
    {T₇ : ∀ b c d, J₅ b c → J₆ b d → J₈ c d → Type*}
    {T₈ : ∀ b c e, J₅ b c → J₇ b e → J₉ c e → Type*}
    {T₉ : ∀ b d e, J₆ b d → J₇ b e → J₀ d e → Type*}
    {T₀ : ∀ c d e, J₈ c d → J₉ c e → J₀ d e → Type*}
    [∀ a b c x y z, Fintype (T₁ a b c x y z)] [∀ a b d x y z, Fintype (T₂ a b d x y z)]
    [∀ a b e x y z, Fintype (T₃ a b e x y z)] [∀ a c d x y z, Fintype (T₄ a c d x y z)]
    [∀ a c e x y z, Fintype (T₅ a c e x y z)] [∀ a d e x y z, Fintype (T₆ a d e x y z)]
    [∀ b c d x y z, Fintype (T₇ b c d x y z)] [∀ b c e x y z, Fintype (T₈ b c e x y z)]
    [∀ b d e x y z, Fintype (T₉ b d e x y z)] [∀ c d e x y z, Fintype (T₀ c d e x y z)]
    (wA : A → k) (wB : B' → k) (wC : C → k) (wD : D → k) (wE : E → k)
    (v₁ : ∀ a b, J₁ a b → k) (v₂ : ∀ a c, J₂ a c → k) (v₃ : ∀ a d, J₃ a d → k)
    (v₄ : ∀ a e, J₄ a e → k) (v₅ : ∀ b c, J₅ b c → k) (v₆ : ∀ b d, J₆ b d → k)
    (v₇ : ∀ b e, J₇ b e → k) (v₈ : ∀ c d, J₈ c d → k) (v₉ : ∀ c e, J₉ c e → k)
    (v₀ : ∀ d e, J₀ d e → k)
    (N : ∀ a b d e x₁ x₃ x₄ x₆ x₇ x₀, T₂ a b d x₁ x₃ x₆ → T₃ a b e x₁ x₄ x₇ →
      T₆ a d e x₃ x₄ x₀ → T₉ b d e x₆ x₇ x₀ → k)
    (X Y : ∀ a b c d e x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀, T₁ a b c x₁ x₂ x₅ → T₂ a b d x₁ x₃ x₆ →
      T₃ a b e x₁ x₄ x₇ → T₄ a c d x₂ x₃ x₈ → T₅ a c e x₂ x₄ x₉ → T₆ a d e x₃ x₄ x₀ →
      T₇ b c d x₅ x₆ x₈ → T₈ b c e x₅ x₇ x₉ → T₉ b d e x₆ x₇ x₀ → T₀ c d e x₈ x₉ x₀ → k)
    (hX : ∀ a b c d e x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₀,
      X a b c d e x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₀ =
        N a b d e x₁ x₃ x₄ x₆ x₇ x₀ y₂ y₃ y₆ y₉ *
          Y a b c d e x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₀) :
    (∑ a, wA a * ∑ b, wB b * ∑ c, wC c * ∑ d, wD d * ∑ e, wE e *
      ∑ x₁, v₁ a b x₁ * ∑ x₂, v₂ a c x₂ * ∑ x₃, v₃ a d x₃ * ∑ x₄, v₄ a e x₄ * ∑ x₅, v₅ b c x₅ *
      ∑ x₆, v₆ b d x₆ * ∑ x₇, v₇ b e x₇ * ∑ x₈, v₈ c d x₈ * ∑ x₉, v₉ c e x₉ * ∑ x₀, v₀ d e x₀ *
      ∑ y₁, ∑ y₂, ∑ y₃, ∑ y₄, ∑ y₅, ∑ y₆, ∑ y₇, ∑ y₈, ∑ y₉, ∑ y₀,
        X a b c d e x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₀) =
      ∑ a, wA a * ∑ d, wD d * ∑ e, wE e * ∑ x₃, v₃ a d x₃ * ∑ x₄, v₄ a e x₄ * ∑ x₀, v₀ d e x₀ *
      ∑ b, wB b * ∑ x₁, v₁ a b x₁ * ∑ x₆, v₆ b d x₆ * ∑ x₇, v₇ b e x₇ *
      ∑ y₆, ∑ y₂, ∑ y₃, ∑ y₉, N a b d e x₁ x₃ x₄ x₆ x₇ x₀ y₂ y₃ y₆ y₉ *
        ∑ c, wC c * ∑ x₂, v₂ a c x₂ * ∑ x₅, v₅ b c x₅ * ∑ x₈, v₈ c d x₈ * ∑ x₉, v₉ c e x₉ *
        ∑ y₁, ∑ y₄, ∑ y₅, ∑ y₇, ∑ y₈, ∑ y₀,
          Y a b c d e x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ y₀ := by
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  -- the sums over `b` follow those over `d`, `e` and the three triangles of `a`, `d`, `e`
  exact (Finset.sum_congr rfl fun b _ => congrArg _ <|
    (Finset.sum_congr rfl fun c _ => congrArg _ <| Finset.sum_congr rfl fun d _ =>
      congrArg _ <| Finset.sum_congr rfl fun e _ => congrArg _ <| (sum_mul_ten_reorder (k := k)
        _ _ _ _ _ _ _ _ _ _ _).trans <| Finset.sum_congr rfl fun x₃ _ => congrArg _ <|
      Finset.sum_congr rfl fun x₄ _ => congrArg _ <| Finset.sum_congr rfl fun x₀ _ => congrArg _ <|
      Finset.sum_congr rfl fun x₁ _ => congrArg _ <| Finset.sum_congr rfl fun x₆ _ => congrArg _ <|
      Finset.sum_congr rfl fun x₇ _ => congrArg _ <|
      (Finset.sum_congr rfl fun x₂ _ => congrArg _ <|
        (Finset.sum_congr rfl fun x₅ _ => congrArg _ <|
          (Finset.sum_congr rfl fun x₈ _ => congrArg _ <|
            (Finset.sum_congr rfl fun x₉ _ => congrArg _ <|
              sum_ten_reorder _ _ _ (hX a b c d e x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀)).trans
            (sum_mul_four_comm _ _ _)).trans (sum_mul_four_comm _ _ _)).trans
          (sum_mul_four_comm _ _ _)).trans (sum_mul_four_comm _ _ _)).trans <|
      (sum_mul_sum_comm _ _ _).trans <| Finset.sum_congr rfl fun d _ => congrArg _ <|
      (sum_mul_sum_comm _ _ _).trans <| Finset.sum_congr rfl fun e _ => congrArg _ <|
      (sum_mul_sum_comm _ _ _).trans <| Finset.sum_congr rfl fun x₃ _ => congrArg _ <|
      (sum_mul_sum_comm _ _ _).trans <| Finset.sum_congr rfl fun x₄ _ => congrArg _ <|
      (sum_mul_sum_comm _ _ _).trans <| Finset.sum_congr rfl fun x₀ _ => congrArg _ <|
      (sum_mul_sum_comm _ _ _).trans <| Finset.sum_congr rfl fun x₁ _ => congrArg _ <|
      (sum_mul_sum_comm _ _ _).trans <| Finset.sum_congr rfl fun x₆ _ => congrArg _ <|
      (sum_mul_sum_comm _ _ _).trans <| Finset.sum_congr rfl fun x₇ _ => congrArg _ <|
      sum_mul_four_comm _ _ _).trans <|
    (sum_mul_sum_comm _ _ _).trans <| Finset.sum_congr rfl fun d _ => congrArg _ <|
    (sum_mul_sum_comm _ _ _).trans <| Finset.sum_congr rfl fun e _ => congrArg _ <|
    (sum_mul_sum_comm _ _ _).trans <| Finset.sum_congr rfl fun x₃ _ => congrArg _ <|
    (sum_mul_sum_comm _ _ _).trans <| Finset.sum_congr rfl fun x₄ _ => congrArg _ <|
    sum_mul_sum_comm _ _ _

omit [IsAlgClosed k] in
/-- The sums left by the (2,4) move, with the sum along the long side of `01345` inside. -/
theorem sum_cancellingSimplices
    {T : ∀ a d e, J₃ a d → J₄ a e → J₀ d e → Type*} {L : Type*} [Fintype L]
    {U₁ : ∀ a b d, J₁ a b → J₃ a d → J₆ b d → Type*}
    {U₂ : ∀ a b e, J₁ a b → J₄ a e → J₇ b e → Type*}
    {U₃ : ∀ b d e, J₆ b d → J₇ b e → J₀ d e → Type*}
    [∀ a d e x y z, Fintype (T a d e x y z)] [∀ a b d x y z, Fintype (U₁ a b d x y z)]
    [∀ a b e x y z, Fintype (U₂ a b e x y z)] [∀ b d e x y z, Fintype (U₃ b d e x y z)]
    (wA : A → k) (wB : B' → k) (wD : D → k) (wE : E → k)
    (v₁ : ∀ a b, J₁ a b → k) (v₃ : ∀ a d, J₃ a d → k) (v₄ : ∀ a e, J₄ a e → k)
    (v₆ : ∀ b d, J₆ b d → k) (v₇ : ∀ b e, J₇ b e → k) (v₀ : ∀ d e, J₀ d e → k) (Q : L → k)
    (N : ∀ a b d e x₁ x₃ x₄ x₆ x₇ x₀, U₁ a b d x₁ x₃ x₆ → U₂ a b e x₁ x₄ x₇ →
      T a d e x₃ x₄ x₀ → U₃ b d e x₆ x₇ x₀ → k)
    (F : ∀ a b d e x₁ x₃ x₄ x₆ x₇ x₀, U₁ a b d x₁ x₃ x₆ → U₂ a b e x₁ x₄ x₇ →
      T a d e x₃ x₄ x₀ → U₃ b d e x₆ x₇ x₀ → L → k) :
    (∑ a, wA a * ∑ d, wD d * ∑ e, wE e * ∑ x₃, v₃ a d x₃ * ∑ x₄, v₄ a e x₄ * ∑ x₀, v₀ d e x₀ *
      ∑ b, wB b * ∑ x₁, v₁ a b x₁ * ∑ x₆, v₆ b d x₆ * ∑ x₇, v₇ b e x₇ *
      ∑ t, ∑ u₁, ∑ u₂, ∑ u₃, N a b d e x₁ x₃ x₄ x₆ x₇ x₀ u₁ u₂ t u₃ *
        ∑ l, F a b d e x₁ x₃ x₄ x₆ x₇ x₀ u₁ u₂ t u₃ l * Q l) =
      ∑ a, wA a * ∑ d, wD d * ∑ e, wE e * ∑ x₃, v₃ a d x₃ * ∑ x₄, v₄ a e x₄ * ∑ x₀, v₀ d e x₀ *
      ∑ t, ∑ l, Q l * ∑ b, wB b * ∑ x₁, v₁ a b x₁ * ∑ x₆, v₆ b d x₆ * ∑ x₇, v₇ b e x₇ *
      ∑ u₁, ∑ u₂, ∑ u₃, F a b d e x₁ x₃ x₄ x₆ x₇ x₀ u₁ u₂ t u₃ l *
        N a b d e x₁ x₃ x₄ x₆ x₇ x₀ u₁ u₂ t u₃ := by
  refine Finset.sum_congr rfl fun a _ => congrArg _ <| Finset.sum_congr rfl fun d _ => congrArg _ <|
    Finset.sum_congr rfl fun e _ => congrArg _ <| Finset.sum_congr rfl fun x₃ _ => congrArg _ <|
    Finset.sum_congr rfl fun x₄ _ => congrArg _ <| Finset.sum_congr rfl fun x₀ _ => congrArg _ ?_
  refine (Finset.sum_congr rfl fun b _ => congrArg _ <|
    (Finset.sum_congr rfl fun x₁ _ => congrArg _ <|
      (Finset.sum_congr rfl fun x₆ _ => congrArg _ <|
        (Finset.sum_congr rfl fun x₇ _ => congrArg _ <| Finset.sum_congr rfl fun t _ => ?_).trans
          (sum_mul_two_comm _ Q _)).trans (sum_mul_two_comm _ Q _)).trans
      (sum_mul_two_comm _ Q _)).trans (sum_mul_two_comm _ Q _)
  simp only [Finset.mul_sum]
  refine ((Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => Finset.sum_comm).trans
    ((Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm).trans Finset.sum_comm)).trans ?_
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u₁ _ =>
    Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₃ _ => by ring

end Sums

/-- A basis pairs with its dual family to one. -/
theorem tracePairing_homDual_homBasis {A X : B} (f g : A ⟶ X)
    (i : Fin (Module.finrank k (f ⟶ g))) :
    h.tracePairing S g f (homDual h S f g i) (homBasis h f g i) = 1 := by
  have := h.isPerfPair_tracePairing S g f
  refine (LinearMap.congr_fun ((h.tracePairing S g f).apply_symm_toPerfPair_self
    ((homBasis h f g).coord i)) (homBasis h f g i)).trans ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- **The (1,5) identity** (Lemma 4.3.6) follows from the (2,4) identity, the cancellation and
the balance at a new vertex. -/
theorem identityOneFive_of (hdim : (Bicategory.dim B k) ≠ 0) (h24 : IdentityTwoFour h S)
    (hc : IsCancelling h S) (hbal : IsBalanced h S) : IdentityOneFive h S := by
  intro o01 o02 o03 o05 o12 o13 o15 o23 o25 o35 s01 s02 s03 s05 s12 s13 s15 s23 s25 s35
    t012 u012 t013 u013 t015 u015 t023 u023 t025 u025 t035 u035 t123 u123 t125 u125 t135 u135
    t235 u235 a0123 b0125 a0135 b0235 a1235 E04 E14 E24 E34 E45 R014 R024 R034 R045 R124 R134
    R145 R234 R245 R345
  let Q : (assocLeft M t013 t035 ⟶ assocRight M t135 t015) → k := fun c =>
    posValue h S t012 t123 t235 t013 t023 t125 t135 t015 t025 t035 a0123 c a1235 b0125 b0235
  have hQ : IsLinearMap k Q := isLinearMap_endUnitEquiv_backTrace h S
    (pentagonPos_isLinearMap₂ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hne := h.dim_ne_zero S t035
  -- the sum is the number at the new vertex times the symbol on the other side
  trans (Bicategory.dim B k)⁻¹ *
    ((h.dim S t035)⁻¹ * Q a0135 * vertexSum h S t035 E04 E34 E45 R034 R045 R345)
  · rw [hbal s03 s35 s05 t035 u035]
    change Q a0135 = _
    field_simp
  refine congrArg _ (Eq.symm ?_)
  refine (sum_fiveSimplices (k := k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun i04 i14 i34 i45 j014 j034 j045 j134 j145 j345 y0134 y0145 y0345 y1345 =>
      negValue h S t013 ((R134 i14 i34).hom j134) ((R345 i34 i45).hom j345)
        ((R014 i04 i14).hom j014) ((R034 i04 i34).hom j034) t135 ((R145 i14 i45).hom j145) t015
        t035 ((R045 i04 i45).hom j045) (homBasis h _ _ y0345) a0135 (homDual h S _ _ y1345)
        (homDual h S _ _ y0145) (homDual h S _ _ y0134)) _
    (fun i04 i14 i24 i34 i45 j014 j024 j034 j045 j124 j134 j145 j234 j245 j345 y0124 y0134
        y0145 y0234 y0245 y0345 y1234 y1245 y1345 y2345 =>
      negValue h S t123 ((R234 i24 i34).hom j234) ((R345 i34 i45).hom j345)
          ((R124 i14 i24).hom j124) ((R134 i14 i34).hom j134) t235 ((R245 i24 i45).hom j245) t125
          t135 ((R145 i14 i45).hom j145) (homBasis h _ _ y1345) a1235 (homDual h S _ _ y2345)
          (homDual h S _ _ y1245) (homDual h S _ _ y1234) *
        posValue h S t023 ((R234 i24 i34).hom j234) ((R345 i34 i45).hom j345)
          ((R024 i04 i24).hom j024) ((R034 i04 i34).hom j034) t235 ((R245 i24 i45).hom j245) t025
          t035 ((R045 i04 i45).hom j045) (homBasis h _ _ y0234) (homBasis h _ _ y0245)
          (homBasis h _ _ y2345) b0235 (homDual h S _ _ y0345) *
        posValue h S t012 ((R124 i14 i24).hom j124) ((R245 i24 i45).hom j245)
          ((R014 i04 i14).hom j014) ((R024 i04 i24).hom j024) t125 ((R145 i14 i45).hom j145) t015
          t025 ((R045 i04 i45).hom j045) (homBasis h _ _ y0124) (homBasis h _ _ y0145)
          (homBasis h _ _ y1245) b0125 (homDual h S _ _ y0245) *
        posValue h S t012 t123 ((R234 i24 i34).hom j234) t013 t023 ((R124 i14 i24).hom j124)
          ((R134 i14 i34).hom j134) ((R014 i04 i14).hom j014) ((R024 i04 i24).hom j024)
          ((R034 i04 i34).hom j034) a0123 (homBasis h _ _ y0134) (homBasis h _ _ y1234)
          (homDual h S _ _ y0124) (homDual h S _ _ y0234))
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_).trans ?_
  · ring
  -- the (2,4) identity
  refine Eq.trans
    (Finset.sum_congr rfl fun i04 _ => congrArg _ <| Finset.sum_congr rfl fun i34 _ =>
      congrArg _ <| Finset.sum_congr rfl fun i45 _ => congrArg _ <| Finset.sum_congr rfl
      fun j034 _ => congrArg _ <| Finset.sum_congr rfl fun j045 _ => congrArg _ <|
      Finset.sum_congr rfl fun j345 _ => congrArg _ <| Finset.sum_congr rfl fun i14 _ =>
      congrArg _ <| Finset.sum_congr rfl fun j014 _ => congrArg _ <| Finset.sum_congr rfl
      fun j134 _ => congrArg _ <| Finset.sum_congr rfl fun j145 _ => congrArg _ <|
      Finset.sum_congr rfl fun y0345 _ => Finset.sum_congr rfl fun y0134 _ => Finset.sum_congr rfl
      fun y0145 _ => Finset.sum_congr rfl fun y1345 _ => congrArg _
        (h24 s01 s02 s03 (E04.isSimple i04) s05 s12 s13 (E14.isSimple i14) s15 s23 s25
          (E34.isSimple i34) s35 (E45.isSimple i45) t012 u012 t013 u013 _
          ((R014 i04 i14).simple j014) t015 u015 t023 u023 t025 u025 _
          ((R034 i04 i34).simple j034) t035 u035 _ ((R045 i04 i45).simple j045) t123 u123 t125
          u125 _ ((R134 i14 i34).simple j134) t135 u135 _ ((R145 i14 i45).simple j145) t235 u235
          _ ((R345 i34 i45).simple j345) a0123 b0125 _ _ b0235 _ a1235 _ E24 (R024 i04)
          (R124 i14) (fun i24 => R234 i24 i34) fun i24 => R245 i24 i45).symm) ?_
  refine (sum_cancellingSimplices (k := k) _ _ _ _ _ _ _ _ _ _
    (fun l => Q (homBasis h (assocLeft M t013 t035) (assocRight M t135 t015) l)) _ _).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun i04 _ => congrArg _ <| Finset.sum_congr rfl fun i34 _ =>
    congrArg _ <| Finset.sum_congr rfl fun i45 _ => congrArg _ <| Finset.sum_congr rfl fun j034 _ =>
    congrArg _ <| Finset.sum_congr rfl fun j045 _ => congrArg _ <| Finset.sum_congr rfl
    fun j345 _ => congrArg _ <| Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => congrArg _
      ((hc s01 s13 (E34.isSimple i34) (E45.isSimple i45) s03 s35 (E04.isSimple i04) s15 s05
        t013 u013 _ ((R034 i04 i34).simple j034) _ ((R045 i04 i45).simple j045) t015 u015
        t135 u135 _ ((R345 i34 i45).simple j345) t035 u035 E14 (R014 i04)
        (fun i14 => R134 i14 i34) (fun i14 => R145 i14 i45) _ _).1 a0135 _)) ?_
  simp only [vertexSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i04 _ => Finset.sum_congr rfl fun i34 _ =>
    Finset.sum_congr rfl fun i45 _ => Finset.sum_congr rfl fun j034 _ =>
    Finset.sum_congr rfl fun j045 _ => Finset.sum_congr rfl fun j345 _ => ?_
  simp only [tracePairing_homDual_homBasis, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← sum_tracePairing_homDual_mul h S hQ a0135]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

end DouglasReutter.Moves
