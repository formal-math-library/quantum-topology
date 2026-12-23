import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative.Sanity
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Lattice

universe u

open CategoryTheory
open Limits MonoidalCategory HomotopicalAlgebra
open MorphismProperty
open CategoryTheory Limits Opposite
open SSet MonoidalCategory
open CartesianMonoidalCategory MonoidalClosed
open SimplicialCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative.BoolModel

open Simplicial

/-- The vertex of `N(Fin∗)` given by the pointed finite set `⟨k⟩`. -/
abbrev finPointedNerveVertex (k : ℕ) :
    finPointedNerve.{0} _⦋0⦌ :=
  ULift.up <| ComposableArrows.mk₀ <| FinPointed.of k

/-- The edge of `N(Fin∗)` given by the inert map `ρⁱ : ⟨k⟩ → ⟨1⟩`. -/
abbrev finPointedInertEdge (k : ℕ)
    (i : Fin k) : finPointedNerve.{0} _⦋1⦌ :=
  ULift.up <| ComposableArrows.mk₁ <| FinPointed.proj k i

namespace NerveTools

section Arrows
variable {C : Type}
variable [Category.{0} C]

theorem arrow_conj {a b a' b' : C}
    (φ : a ⟶ b) (hl : a' = a) (hr : b = b') :
    Arrow.mk (eqToHom hl ≫ φ ≫ eqToHom hr) =
      Arrow.mk φ := by
  obtain rfl := hl
  obtain rfl := hr
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

theorem arrow_comp {a₀ a₁ a₂ b₀ b₁ b₂ : C}
    (φ₀ : a₀ ⟶ a₁) (φ₁ : a₁ ⟶ a₂)
    (ψ₀ : b₀ ⟶ b₁) (ψ₁ : b₁ ⟶ b₂)
    (h₀ : Arrow.mk φ₀ = Arrow.mk ψ₀)
    (h₁ : Arrow.mk φ₁ = Arrow.mk ψ₁) :
    Arrow.mk (φ₀ ≫ φ₁) =
      Arrow.mk (ψ₀ ≫ ψ₁) := by
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).1 h₀
  obtain ⟨_, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).1 h₁
  rw [(Arrow.mk_inj _ _).mp h₀, (Arrow.mk_inj _ _).mp h₁]

theorem arrow_map {K : Type} [Category.{0} K]
    (F : C ⥤ K) {a b a' b' : C}
    {φ : a ⟶ b} {ψ : a' ⟶ b'}
    (e : Arrow.mk φ = Arrow.mk ψ) :
    Arrow.mk (F.map φ) =
      Arrow.mk (F.map ψ) := by
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).1 e
  rw [(Arrow.mk_inj _ _).mp e]

theorem arrow_eq {a b : C} {φ ψ : a ⟶ b}
    (e : Arrow.mk φ = Arrow.mk ψ) : φ = ψ :=
  (Arrow.mk_inj _ _).1 e

end Arrows

/-- `φ : a ⟶ b` is `F`-coCartesian in the strict sense of ordinary categories: whenever
`F.map ψ` factors through `F.map φ`, there is exactly one factorisation of `ψ` through `φ`
lying over the given one. -/
def IsStrongCocart {C K : Type}
    [Category.{0} C] [Category.{0} K]
    (F : C ⥤ K) {a b : C} (φ : a ⟶ b) : Prop :=
  ∀ {c : C} (ψ : a ⟶ c) (θ : F.obj b ⟶ F.obj c),
    F.map φ ≫ θ = F.map ψ →
      ∃! m : b ⟶ c, φ ≫ m = ψ ∧ F.map m = θ

theorem IsStrongCocart.of_arrow {C K : Type}
    [Category.{0} C] [Category.{0} K]
    {F : C ⥤ K} {a b a' b' : C}
    {φ : a ⟶ b} {φ' : a' ⟶ b'}
    (hφ : IsStrongCocart F φ)
    (e : Arrow.mk φ' = Arrow.mk φ) :
    IsStrongCocart F φ' := by
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).1 e
  rwa [(Arrow.mk_inj _ _).mp e]

section Horn
variable {D : Type}
variable [Category.{0} D] {n : ℕ}

/-- The simplex of the horn `Λ[n+2, 0]` determined by a map `θ` into `⦋n + 2⦌` that misses
at least one nonzero vertex. -/
def hs {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n + 2⦌)
    (hθ : ∃ v, v ≠ 0 ∧ ∀ i, θ.toOrderHom i ≠ v) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌ :=
  ⟨stdSimplex.objMk θ.toOrderHom, by
    rcases hθ with ⟨v, hv, miss⟩
    rw [mem_horn_iff_notMem_range]
    exact ⟨v, hv, by
      rintro ⟨i, hi⟩
      exact miss i hi⟩⟩

variable
  (τ : (Λ[n + 2, 0] : SSet.{0}) ⟶
    nerve D)

/-- The arrow of `D` which `τ` assigns to the pair `i ≤ j` of vertices of a horn simplex `s`. -/
def ar {m : ℕ}
    (s : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
    (i j : Fin (m + 1)) (hij : i ≤ j) : Arrow D :=
  Arrow.mk <| (τ.app _ s).map <| homOfLE hij

theorem ar_map {m l : ℕ}
    (s : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
    (θ : ⦋l⦌ ⟶ ⦋m⦌) (i j : Fin (l + 1))
    (hij : i ≤ j) :
    ar τ ((Λ[n + 2, 0] : SSet.{0}).map θ.op s)
        i j hij =
      ar τ s (θ.toOrderHom i)
        (θ.toOrderHom j)
        (θ.toOrderHom.monotone hij) := by
  rw [ar, NatTrans.naturality_apply]
  rfl

theorem ar_eq_of {m l : ℕ}
    (s : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
    (r : (Λ[n + 2, 0] : SSet.{0}) _⦋l⦌)
    (i j : Fin (m + 1)) (hij : i ≤ j)
    (p q : Fin (l + 1)) (hpq : p ≤ q)
    (start : s.1 i = r.1 p)
    (stop : s.1 j = r.1 q) :
    ar τ s i j hij =
      ar τ r p q hpq := by
  -- `s` and `r` restrict to one and the same edge
  have same :
      (Λ[n + 2, 0] : SSet.{0}).map
          (SimplexCategory.mkOfLe i j hij).op s =
        (Λ[n + 2, 0] : SSet.{0}).map
          (SimplexCategory.mkOfLe p q hpq).op r := by
    refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
    fin_cases x
    exacts [start, stop]
  refine (ar_map τ s (SimplexCategory.mkOfLe i j hij) 0 1 (Fin.zero_le _)).symm.trans ?_
  rw [same]
  exact ar_map τ r (SimplexCategory.mkOfLe p q hpq) 0 1 (Fin.zero_le _)

theorem one_ne_zero' : (1 : Fin (n + 3)) ≠ 0 := fun e =>
  absurd (congrArg Fin.val e) (by simp)

theorem two_ne_zero' : (2 : Fin (n + 3)) ≠ 0 := fun e =>
  absurd (congrArg Fin.val e) (by rw [Fin.val_two]; simp)

theorem one_ne_two' : (1 : Fin (n + 3)) ≠ 2 := fun e =>
  absurd (congrArg Fin.val e) (by rw [Fin.val_two]; simp)

/-- Picks a vertex of `Λ[n+2, 0]` which is neither `0` nor `v`. It also avoids every `u ≤ v`
other than `u = 1`. -/
def jOf (v : Fin (n + 3)) :
    Fin (n + 3) :=
  if v = 1 then 2 else 1

theorem jOf_ne_zero (v : Fin (n + 3)) :
    jOf v ≠ 0 := by
  unfold jOf
  split_ifs with h
  exacts [two_ne_zero', one_ne_zero']

theorem jOf_ne (v : Fin (n + 3)) :
    jOf v ≠ v := by
  unfold jOf
  split_ifs with h
  · rw [h]
    exact one_ne_two'.symm
  · exact fun e => h e.symm

/-- The vertex `v`, as a simplex of the horn. -/
def vtx (v : Fin (n + 3)) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ v)
    ⟨jOf v, jOf_ne_zero v,
      fun _ => (jOf_ne v).symm⟩

/-- The value of `τ` at the vertex `v`, an object of `D`. -/
def V (v : Fin (n + 3)) : D :=
  (τ.app _ (vtx v)).obj 0

theorem obj_eq {m : ℕ}
    (s : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
    (i : Fin (m + 1)) :
    (τ.app _ s).obj i = V τ (s.1 i) := by
  have key := ar_eq_of τ s (vtx (s.1 i)) i i le_rfl 0 0 le_rfl rfl rfl
  refine congrArg Arrow.left key

/-- The edge `u → v`, as a simplex of the horn. -/
def edg (u v : Fin (n + 3)) (huv : u ≤ v)
    (hw : ∃ w, w ≠ 0 ∧ w ≠ u ∧ w ≠ v) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe u v huv) <| by
    rcases hw with ⟨w, w0, wu, wv⟩
    refine ⟨w, w0, fun i => ?_⟩
    fin_cases i
    exacts [wu.symm, wv.symm]

/-- What `τ` does to the edge `u → v`, with its endpoints corrected to `V u` and `V v`. -/
def A (u v : Fin (n + 3)) (huv : u ≤ v)
    (hw : ∃ w, w ≠ 0 ∧ w ≠ u ∧ w ≠ v) :
    V τ u ⟶ V τ v :=
  eqToHom (obj_eq τ (edg u v huv hw) 0).symm
    ≫ (τ.app _ (edg u v huv hw)).map
        (homOfLE (Fin.zero_le 1))
    ≫ eqToHom (obj_eq τ (edg u v huv hw) 1)

theorem ar_eq_A {m : ℕ}
    (s : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
    (i j : Fin (m + 1)) (hij : i ≤ j)
    (hw : ∃ w, w ≠ 0 ∧
      w ≠ s.1 i ∧ w ≠ s.1 j) :
    ar τ s i j hij =
      Arrow.mk (A τ (s.1 i) (s.1 j)
        (stdSimplex.monotone_apply s.1 hij) hw) := by
  have onEdge := ar_eq_of τ s
    (edg (s.1 i) (s.1 j) (stdSimplex.monotone_apply s.1 hij) hw)
    i j hij 0 1 (Fin.zero_le 1) rfl rfl
  refine onEdge.trans ?_
  exact (arrow_conj _ _ _).symm

theorem A_self (v : Fin (n + 3))
    (hw : ∃ w, w ≠ 0 ∧ w ≠ v ∧ w ≠ v) :
    A τ v v le_rfl hw = 𝟙 _ := by
  have loop := ar_eq_A τ (vtx v) 0 0 le_rfl hw
  apply arrow_eq
  exact loop.symm.trans <| congrArg Arrow.mk <| (τ.app _ (vtx v)).map_id 0

theorem A_comp (x y z : Fin (n + 3))
    (hxy : x ≤ y) (hyz : y ≤ z)
    (w : Fin (n + 3)) (w0 : w ≠ 0)
    (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) :
    A τ x y hxy ⟨w, w0, wx, wy⟩ ≫
        A τ y z hyz ⟨w, w0, wy, wz⟩ =
      A τ x z (hxy.trans hyz)
        ⟨w, w0, wx, wz⟩ := by
  -- `w` is missed by the triangle on `x`, `y`, `z`, which is therefore a simplex of the horn
  let tri := hs (SimplexCategory.mkOfLeComp x y z hxy hyz)
    ⟨w, w0, by
      intro i
      fin_cases i
      exacts [wx.symm, wy.symm, wz.symm]⟩
  have e₀₁ := ar_eq_A τ tri 0 1 (by decide) ⟨w, w0, wx, wy⟩
  have e₁₂ := ar_eq_A τ tri 1 2 (by decide) ⟨w, w0, wy, wz⟩
  have e₀₂ := ar_eq_A τ tri 0 2 (by decide) ⟨w, w0, wx, wz⟩
  have functorial := congrArg Arrow.mk
    ((τ.app _ tri).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
  apply arrow_eq
  refine (arrow_comp _ _ _ _ e₀₁.symm e₁₂.symm).trans ?_
  exact functorial.symm.trans e₀₂

theorem jOf_ne_of {u v : Fin (n + 3)}
    (hu : u ≠ 1) (huv : u ≤ v) :
    jOf v ≠ u := by
  unfold jOf
  split_ifs with h
  · subst h
    intro e
    have small : u.val ≤ 1 := by
      simpa [Fin.le_iff_val_le_val] using huv
    have two := congrArg Fin.val e
    rw [Fin.val_two] at two
    omega
  · exact hu.symm

theorem eq_zero_of_le_one {u : Fin (n + 3)}
    (hu : u ≠ 1) (hle : u ≤ 1) :
    u = 0 := by
  have small : u.val ≤ 1 := by
    simpa [Fin.le_iff_val_le_val] using hle
  have off : u.val ≠ 1 := by
    intro e
    exact hu (Fin.ext (by simpa using e))
  have zero : u.val = 0 := by omega
  exact Fin.ext (by rw [zero, Fin.val_zero])

end Horn

section Lift
variable {D E : Type}
variable [Category.{0} D] [Category.{0} E]
variable (P : D ⥤ E)

/-- The edge of the nerve given by a strongly `P`-coCartesian arrow is coCartesian for `N(P)`. -/
theorem isCocartesianEdge_nerveMap
    {a b : D} (φ : a ⟶ b)
    (hφ : IsStrongCocart P φ) :
    IsCocartesianEdge (nerveMap P)
      (ComposableArrows.mk₁ φ :
        (nerve D) _⦋1⦌) := by
  intro n κ ζ hκ square
  obtain ⟨G, rfl⟩ := yonedaEquiv.symm.surjective ζ
  -- `P` carries the arrows of `κ` to those of `G`
  have over : ∀ {d : ℕ}
      (z : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌)
      (i j : Fin (d + 1)) (hij : i ≤ j),
      Arrow.mk (P.map (ar κ z i j hij).hom) =
        Arrow.mk (G.map
          (homOfLE (stdSimplex.monotone_apply z.1 hij))) := by
    intro d z i j hij
    exact congrArg (fun ξ => Arrow.mk
      ((ξ.app _ z : ComposableArrows E _).map (homOfLE hij))) square.w
  have overObj : ∀ v, P.obj (V κ v) = G.obj v := by
    intro v
    exact congrArg Arrow.left (over (vtx v) 0 0 le_rfl)
  have overArr : ∀ u v huv hw,
      Arrow.mk (P.map (A κ u v huv hw)) =
        Arrow.mk (G.map (homOfLE huv)) := by
    intro u v huv hw
    have onEdge := ar_eq_A κ (edg u v huv hw) 0 1 (Fin.zero_le 1) hw
    refine (arrow_map P onEdge.symm).trans ?_
    exact over (edg u v huv hw) 0 1 (Fin.zero_le 1)
  have off01 : ∃ w, w ≠ 0 ∧ w ≠ (0 : Fin (n + 3)) ∧ w ≠ 1 := by
    refine ⟨2, ?_, ?_, ?_⟩
    exacts [two_ne_zero', two_ne_zero', one_ne_two'.symm]
  -- `κ` starts with the edge `φ`, which is strongly coCartesian
  have cocart₀₁ : IsStrongCocart P (A κ 0 1 (Fin.zero_le 1) off01) := by
    have sameEdge :
        horn.edge (n + 2) 0 0 1 (Fin.zero_le _)
          (by
            rw [Finset.insert_eq_of_mem
              (Finset.mem_insert_self _ _)]
            exact Finset.card_le_two.trans (by omega)) =
          edg 0 1 (Fin.zero_le 1) off01 := by
      refine Subtype.ext (DFunLike.ext _ _ fun v => ?_)
      fin_cases v <;> rfl
    have onEdge : ∀ (u v : Fin (n + 3)) (huv : u ≤ v)
        (hw : ∃ w, w ≠ 0 ∧ w ≠ u ∧ w ≠ v),
        ar κ (edg u v huv hw) 0 1 (Fin.zero_le 1) =
          Arrow.mk (A κ u v huv hw) := fun u v huv hw =>
      ar_eq_A κ (edg u v huv hw) 0 1 (Fin.zero_le 1) hw
    have start : ar κ (edg 0 1 (Fin.zero_le 1) off01)
        0 1 (Fin.zero_le 1) = Arrow.mk φ := by
      unfold ar
      rw [← sameEdge, hκ]
      rfl
    have isφ := (onEdge 0 1 (Fin.zero_le 1) off01).symm.trans start
    intro c ψ θ hθ
    exact hφ.of_arrow isφ ψ θ hθ
  let base : ∀ v, (1 : Fin (n + 3)) ≤ v →
      (P.obj (V κ 1) ⟶ P.obj (V κ v)) := fun v hv =>
    eqToHom (overObj 1) ≫ G.map (homOfLE hv) ≫ eqToHom (overObj v).symm
  have off0 : ∀ v : Fin (n + 3),
      ∃ w, w ≠ 0 ∧ w ≠ (0 : Fin (n + 3)) ∧ w ≠ v := by
    intro v
    have nz := jOf_ne_zero v
    exact ⟨jOf v, nz, nz, jOf_ne v⟩
  have fac : ∀ v (hv : (1 : Fin (n + 3)) ≤ v),
      ∃! m : V κ 1 ⟶ V κ v,
        A κ 0 1 (Fin.zero_le 1) off01 ≫ m =
            A κ 0 v (Fin.zero_le v) (off0 v) ∧
          P.map m = base v hv := by
    intro v hv
    refine cocart₀₁ _ _ (arrow_eq ?_)
    refine (arrow_comp _ _ _ _
      (overArr _ _ _ _) (arrow_conj _ _ _)).trans ?_
    refine Eq.trans ?_ (overArr _ _ _ _).symm
    exact congrArg Arrow.mk (G.map_comp _ _).symm
  choose M hM using fac
  have M_comp : ∀ v (hv : (1 : Fin (n + 3)) ≤ v),
      A κ 0 1 (Fin.zero_le 1) off01 ≫ M v hv =
        A κ 0 v (Fin.zero_le v) (off0 v) :=
    fun v hv => (hM v hv).1.1
  have M_map : ∀ v (hv : (1 : Fin (n + 3)) ≤ v),
      P.map (M v hv) = base v hv :=
    fun v hv => (hM v hv).1.2
  have M_uniq : ∀ v (hv : (1 : Fin (n + 3)) ≤ v) (m : V κ 1 ⟶ V κ v),
      A κ 0 1 (Fin.zero_le 1) off01 ≫ m =
          A κ 0 v (Fin.zero_le v) (off0 v) →
        P.map m = base v hv → M v hv = m :=
    fun v hv m m₁ m₂ => ((hM v hv).2 m ⟨m₁, m₂⟩).symm
  -- the filler uses the arrows `M` out of the vertex `1`, and those of `κ` everywhere else
  let fill : ∀ u v : Fin (n + 3), u ≤ v →
      (V κ u ⟶ V κ v) := fun u v huv =>
    if hu : u = 1 then
      eqToHom (congrArg (V κ) hu) ≫ M v (hu ▸ huv)
    else
      A κ u v huv
        ⟨jOf v, jOf_ne_zero v, jOf_ne_of hu huv, jOf_ne v⟩
  have fill_one : ∀ v hv, fill 1 v hv = M v hv := fun v hv => by
    simp only [fill, dif_pos rfl, eqToHom_refl, Category.id_comp]
  have fill_eq : ∀ u v huv (w : Fin (n + 3))
      (w0 : w ≠ 0) (wu : w ≠ u) (wv : w ≠ v),
      fill u v huv = A κ u v huv ⟨w, w0, wu, wv⟩ := by
    intro u v huv w w0 wu wv
    by_cases hu : u = 1
    · subst hu
      rw [fill_one]
      refine M_uniq v huv _ ?_ ?_
      · exact A_comp κ 0 1 v (Fin.zero_le 1) huv w w0 w0 wu wv
      · exact arrow_eq ((overArr _ _ _ _).trans (arrow_conj _ _ _).symm)
    · simp only [fill, dif_neg hu]
  have fill_ne : ∀ u v huv (hu : u ≠ 1),
      fill u v huv = A κ u v huv
        ⟨jOf v, jOf_ne_zero v, jOf_ne_of hu huv, jOf_ne v⟩ :=
    fun u v huv hu =>
      fill_eq u v huv (jOf v) (jOf_ne_zero v) (jOf_ne_of hu huv) (jOf_ne v)
  have overFill : ∀ u v huv,
      Arrow.mk (P.map (fill u v huv)) =
        Arrow.mk (G.map (homOfLE huv)) := by
    intro u v huv
    by_cases hu : u = 1
    · subst hu
      rw [fill_one, M_map]
      exact arrow_conj _ _ _
    · rw [fill_ne u v huv hu]
      exact overArr _ _ _ _
  have from_zero : ∀ v w (hvw : v ≤ w),
      A κ 0 v (Fin.zero_le v) (off0 v) ≫ fill v w hvw =
        A κ 0 w (Fin.zero_le w) (off0 w) := by
    intro v w hvw
    by_cases hv : v = 1
    · subst hv
      rw [fill_one]
      exact M_comp w hvw
    · rw [fill_ne v w hvw hv]
      have nz := jOf_ne_zero w
      exact A_comp κ 0 v w _ hvw (jOf w) nz nz
        (jOf_ne_of hv hvw) (jOf_ne w)
  let full : ComposableArrows D (n + 2) :=
    { obj := V κ
      map := fun {u v} θ => fill u v (leOfHom θ)
      map_id := fun v =>
        (fill_eq v v le_rfl (jOf v) (jOf_ne_zero v)
          (jOf_ne v) (jOf_ne v)).trans (A_self κ v _)
      map_comp := fun {u v w} θ η => by
        have huv := leOfHom θ
        have hvw := leOfHom η
        by_cases hu : u = 1
        · subst hu
          rw [fill_one, fill_one]
          refine M_uniq w (huv.trans hvw) _ ?_ ?_
          · rw [← Category.assoc, M_comp v huv]
            exact from_zero v w hvw
          · refine arrow_eq ?_
            rw [Functor.map_comp]
            refine (arrow_comp _ _ (G.map (homOfLE huv)) _ ?_
              (overFill v w hvw)).trans ?_
            · rw [← fill_one v huv]
              exact overFill 1 v huv
            · exact (congrArg Arrow.mk (G.map_comp _ _).symm).trans
                (arrow_conj _ _ _).symm
        · by_cases hv : v = 1
          · subst hv
            have hzero := eq_zero_of_le_one hu huv
            subst hzero
            rw [fill_ne 0 w _ hu, fill_ne 0 1 _ hu, fill_one]
            exact (M_comp w hvw).symm
          · rw [fill_ne u v huv hu, fill_ne v w hvw hv, fill_ne u w _ hu]
            symm
            exact A_comp κ u v w huv hvw (jOf w) (jOf_ne_zero w)
              (jOf_ne_of hu (huv.trans hvw))
              (jOf_ne_of hv hvw) (jOf_ne w) }
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk
    ((SSet.yonedaEquiv (X := nerve D)
      (n := ⦋n + 2⦌)).symm full) ?_ ?_)
  · -- on the horn, the filler is `κ`
    ext m t
    rcases m with ⟨m⟩
    rcases m with ⟨d⟩
    rcases (mem_horn_iff_notMem_range _ _).1 t.2 with ⟨w, w0, hw⟩
    have off : ∀ i, w ≠ t.1 i := fun i e => hw ⟨i, e.symm⟩
    change (_ : ComposableArrows D d) = _
    refine CategoryTheory.Functor.ext
      (fun i => (obj_eq κ t i).symm) (fun i j θ => ?_)
    have filled := congrArg Arrow.mk
      (fill_eq (t.1 i) (t.1 j)
        (stdSimplex.monotone_apply t.1 (leOfHom θ)) w w0 (off i) (off j))
    obtain ⟨_, _, same⟩ := (Arrow.mk_eq_mk_iff _ _).1
      (filled.trans
        (ar_eq_A κ t i j (leOfHom θ) ⟨w, w0, off i, off j⟩).symm)
    exact same
  · -- `P` sends the filler to `G`
    apply SSet.yonedaEquiv.injective
    simp only [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    change (_ : ComposableArrows E (n + 2)) = _
    refine CategoryTheory.Functor.ext
      (fun v => overObj v) (fun u v θ => ?_)
    obtain ⟨_, _, same⟩ :=
      (Arrow.mk_eq_mk_iff _ _).1 (overFill u v (leOfHom θ))
    exact same

end Lift

section Transfer

/-- The map from a simplicial set to its `ULift`. -/
def up (K : SSet.{0}) :
    K ⟶ uliftFunctor.{0}.obj K where
  app _ := TypeCat.ofHom ULift.up

/-- The map from the `ULift` of a simplicial set back to the simplicial set itself. -/
def down (K : SSet.{0}) :
    uliftFunctor.{0}.obj K ⟶ K where
  app _ := TypeCat.ofHom ULift.down

theorem up_down (K : SSet.{0}) :
    up K ≫ down K = 𝟙 K :=
  rfl

theorem down_up (K : SSet.{0}) :
    down K ≫ up K = 𝟙 _ :=
  rfl

theorem isCocartesianEdge_comp_up
    {K M : SSet.{0}} (q : K ⟶ M)
    (ε : K _⦋1⦌)
    (hε : IsCocartesianEdge q ε) :
    IsCocartesianEdge (q ≫ up M) ε := by
  intro n κ ζ hκ square
  have lowered : κ ≫ q = Λ[n + 2, 0].ι ≫ ζ ≫ down M := by
    rw [← Category.assoc, ← square.w,
      Category.assoc, Category.assoc,
      up_down, Category.comp_id]
  obtain ⟨⟨r⟩⟩ := hε n κ (ζ ≫ down M) hκ ⟨lowered⟩
  refine CommSq.HasLift.mk'
    (CommSq.LiftStruct.mk r.l r.fac_left ?_)
  rw [← Category.assoc, r.fac_right,
    Category.assoc, down_up, Category.comp_id]

end Transfer

section NerveExt
variable {D : Type}
variable [Category.{0} D]

/-- Maps into a nerve that agree on edges are equal. -/
theorem nerve_hom_ext {K : SSet.{0}}
    {α β : K ⟶ nerve D}
    (edges : ∀ ε : K _⦋1⦌,
      α.app _ ε = β.app _ ε) :
    α = β := by
  -- every vertex is a face of the degenerate edge on it
  have onVertices : ∀ v : K _⦋0⦌, α.app _ v = β.app _ v := by
    intro v
    have hv := congrArg ((nerve D).δ 0) (edges (K.σ 0 v))
    simp only [SimplicialObject.δ] at hv
    rwa [← NatTrans.naturality_apply,
      ← NatTrans.naturality_apply,
      ← SimplicialObject.δ,
      show (0 : Fin 2) = Fin.castSucc 0 from rfl,
      SSet.δ_comp_σ_self_apply] at hv
  ext ⟨r⟩ x
  induction r using SimplexCategory.rec with
  | _ r =>
    refine (Nerve.strictSegal D).spineInjective ?_
    cases r with
    | zero =>
      exact Path.ext₀ (congrArg
        (fun z => ((Nerve.strictSegal D).spineEquiv 0 z).vertex 0)
        (onVertices x))
    | succ r =>
      refine Path.ext' fun i => ?_
      change (nerve D).map _ (α.app _ x) =
        (nerve D).map _ (β.app _ x)
      iterate 2 rw [← NatTrans.naturality_apply]
      exact edges _

/-- To compare two maps `Δ[r] ⟶ N(D)`, it is enough to compare them on a subcomplex which
contains the spine. -/
theorem nerve_simplex_ext {r : ℕ}
    {α β : Δ[r] ⟶ nerve D}
    (T : (Δ[r] : SSet.{0}).Subcomplex)
    (hT : ∀ i : Fin r,
      stdSimplex.objMk
        (SimplexCategory.mkOfSucc i).toOrderHom ∈ T.obj _)
    (hT₀ : stdSimplex.obj₀Equiv.symm 0 ∈
      T.obj (op ⦋0⦌))
    (hαβ : T.ι ≫ α = T.ι ≫ β) :
    α = β := by
  have agree : ∀ {d : ℕ} (t : Δ[r] _⦋d⦌),
      t ∈ T.obj _ → α.app _ t = β.app _ t := fun t ht =>
    congrArg (fun ξ => ξ.app _ ⟨t, ht⟩) hαβ
  apply SSet.yonedaEquiv.injective
  refine (Nerve.strictSegal D).spineInjective ?_
  cases r with
  | zero =>
    refine Path.ext₀ ?_
    change
      (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
          (α.app _ (SSet.yonedaEquiv (𝟙 Δ[0]))) =
        (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
          (β.app _ (SSet.yonedaEquiv (𝟙 Δ[0])))
    refine congrArg _ (agree _ ?_)
    convert hT₀ using 1
    refine stdSimplex.obj₀Equiv.injective ?_
    exact Fin.ext (by simp)
  | succ r =>
    refine Path.ext' fun i => ?_
    change
      (nerve D).map (SimplexCategory.mkOfSucc i).op
          (α.app _ (SSet.yonedaEquiv (𝟙 _))) =
        (nerve D).map (SimplexCategory.mkOfSucc i).op
          (β.app _ (SSet.yonedaEquiv (𝟙 _)))
    iterate 2 rw [← NatTrans.naturality_apply]
    exact agree _ (hT i)

end NerveExt

section Inner

theorem vertex_mem_horn {n : ℕ}
    (p v : Fin (n + 3)) :
    stdSimplex.obj₀Equiv.symm v ∈
      (horn.{0} (n + 2) p).obj (op ⦋0⦌) := by
  rw [mem_horn_iff_notMem_range]
  -- `p` and `v` cannot exhaust the vertices `0`, `1`, `2`
  obtain ⟨w, wp, wv⟩ : ∃ w : Fin (n + 3), w ≠ p ∧ w ≠ v := by
    by_contra none
    push Not at none
    have at0 := none ⟨0, by omega⟩
    have at1 := none ⟨1, by omega⟩
    have at2 := none ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at at0 at1 at2
    omega
  refine ⟨w, wp, ?_⟩
  rintro ⟨x, hx⟩
  exact wv (hx.symm.trans (by rfl))

theorem spine_mem_horn {n : ℕ}
    {p : Fin (n + 3)} (hp₀ : 0 < p)
    (hp₁ : p < Fin.last (n + 2))
    (s : Fin (n + 2)) :
    stdSimplex.objMk
        (SimplexCategory.mkOfSucc s).toOrderHom ∈
      (horn.{0} (n + 2) p).obj _ := by
  rw [mem_horn_iff_notMem_range]
  have ends : ∀ v,
      v ∈ Set.range (stdSimplex.objMk.{0}
        (SimplexCategory.mkOfSucc s).toOrderHom) →
      v = s.castSucc ∨ v = s.succ := by
    rintro v ⟨x, rfl⟩
    fin_cases x
    exacts [Or.inl rfl, Or.inr rfl]
  by_contra none
  push Not at none
  have near : ∀ v : Fin (n + 3), v ≠ p →
      (v : ℕ) = s ∨ (v : ℕ) = s + 1 := fun v hv => by
    rcases ends v (none v hv) with e | e <;> simp [e]
  have pos : (0 : ℕ) < p := hp₀
  have below : (p : ℕ) < n + 2 := hp₁
  -- the edge from `s` to `s + 1` would have to reach both extreme vertices
  have atStart : (0 : ℕ) = (s : ℕ) ∨ (0 : ℕ) = (s : ℕ) + 1 :=
    near ⟨0, by omega⟩ (fun e => pos.ne (congrArg Fin.val e))
  have atEnd : n + 2 = (s : ℕ) ∨ n + 2 = (s : ℕ) + 1 :=
    near ⟨n + 2, by omega⟩ (fun e => below.ne' (congrArg Fin.val e))
  omega

/-- The nerve of any functor is an inner fibration, once its target is moved along `ULift`. -/
theorem innerFibrations_nerveMap
    {C K : Type}
    [Category.{0} C] [Category.{0} K]
    (F : C ⥤ K) :
    innerFibrations
      (nerveMap F ≫ up (nerve K)) := by
  rintro _ _ _ ⟨p, hp₀, hp₁⟩
  refine ⟨fun {κ ζ} square => ?_⟩
  obtain ⟨r, hr⟩ := Quasicategory.hornFilling hp₀ hp₁ κ
  have lowered : r ≫ nerveMap F = ζ ≫ down _ := by
    refine nerve_simplex_ext _
      (spine_mem_horn hp₀ hp₁) (vertex_mem_horn p 0) ?_
    rw [← Category.assoc, ← hr, ← Category.assoc,
      ← square.w, Category.assoc, Category.assoc,
      up_down, Category.comp_id]
  refine CommSq.HasLift.mk'
    (CommSq.LiftStruct.mk r hr.symm ?_)
  rw [← Category.assoc, lowered,
    Category.assoc, down_up, Category.comp_id]

end Inner

section Sub
variable {D : Type}
variable [Category.{0} D] {d : ℕ}
variable {S : (Δ[d] : SSet.{0}).Subcomplex}
variable
  (φ : (S : SSet.{0}) ⟶
    nerve D)

/-- The simplex of the subcomplex `S` given by an operator `θ`. -/
def ss {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋d⦌)
    (hθ : stdSimplex.objMk θ.toOrderHom ∈
      S.obj (op ⦋m⦌)) :
    (S : SSet.{0}) _⦋m⦌ :=
  ⟨_, hθ⟩

/-- The arrow of `D` which `φ` assigns to the pair `i ≤ j` of vertices of a simplex `s` of `S`. -/
def sAr {m : ℕ}
    (s : (S : SSet.{0}) _⦋m⦌)
    (i j : Fin (m + 1)) (hij : i ≤ j) : Arrow D :=
  Arrow.mk <| (φ.app _ s).map <| homOfLE hij

theorem sAr_eq_of {m l : ℕ}
    (s : (S : SSet.{0}) _⦋m⦌)
    (r : (S : SSet.{0}) _⦋l⦌)
    (i j : Fin (m + 1)) (hij : i ≤ j)
    (p q : Fin (l + 1)) (hpq : p ≤ q)
    (start : s.1 i = r.1 p)
    (stop : s.1 j = r.1 q) :
    sAr φ s i j hij =
      sAr φ r p q hpq := by
  have same :
      (S : SSet.{0}).map
          (SimplexCategory.mkOfLe i j hij).op s =
        (S : SSet.{0}).map
          (SimplexCategory.mkOfLe p q hpq).op r := by
    refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
    fin_cases x
    exacts [start, stop]
  have restrict : ∀ {c : ℕ} (t : (S : SSet.{0}) _⦋c⦌)
      (u v : Fin (c + 1)) (huv : u ≤ v),
      sAr φ ((S : SSet.{0}).map
          (SimplexCategory.mkOfLe u v huv).op t)
          0 1 (Fin.zero_le _) =
        sAr φ t u v huv := by
    intro c t u v huv
    unfold sAr
    rw [NatTrans.naturality_apply]
    rfl
  rw [← restrict s, ← restrict r, same]

variable
  (hV : ∀ v : Fin (d + 1),
    stdSimplex.objMk
        (SimplexCategory.const ⦋0⦌ ⦋d⦌ v).toOrderHom ∈
      S.obj (op ⦋0⦌))

/-- The object of `D` which `φ` assigns to the vertex `v`. -/
def sV (v : Fin (d + 1)) : D :=
  (φ.app _ (ss _ (hV v))).obj 0

theorem sObj_eq {m : ℕ}
    (s : (S : SSet.{0}) _⦋m⦌)
    (i : Fin (m + 1)) :
    (φ.app _ s).obj i =
      sV φ hV (s.1 i) := by
  have key := sAr_eq_of φ s (ss _ (hV (s.1 i)))
    i i le_rfl 0 0 le_rfl rfl rfl
  exact congrArg Arrow.left key

/-- The morphism from `sV v` to `sV w` which `φ` assigns to the edge from `v` to `w`. -/
def sA (v w : Fin (d + 1))
    (hvw : v ≤ w)
    (edge : stdSimplex.objMk
        (SimplexCategory.mkOfLe v w hvw).toOrderHom ∈
      S.obj (op ⦋1⦌)) :
    sV φ hV v ⟶ sV φ hV w :=
  eqToHom (sObj_eq φ hV (ss _ edge) 0).symm ≫
    (φ.app _ (ss _ edge)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (sObj_eq φ hV (ss _ edge) 1)

theorem sAr_eq_A {m : ℕ}
    (s : (S : SSet.{0}) _⦋m⦌)
    (i j : Fin (m + 1)) (hij : i ≤ j)
    (edge : stdSimplex.objMk
        (SimplexCategory.mkOfLe (s.1 i) (s.1 j)
          (stdSimplex.monotone_apply s.1 hij)).toOrderHom ∈
      S.obj (op ⦋1⦌)) :
    sAr φ s i j hij =
      Arrow.mk (sA φ hV (s.1 i) (s.1 j) _ edge) := by
  have onEdge := sAr_eq_of φ s (ss _ edge)
    i j hij 0 1 (Fin.zero_le 1) rfl rfl
  exact onEdge.trans (arrow_conj _ _ _).symm

theorem sA_self (v : Fin (d + 1))
    (edge : stdSimplex.objMk
        (SimplexCategory.mkOfLe v v le_rfl).toOrderHom ∈
      S.obj (op ⦋1⦌)) :
    sA φ hV v v le_rfl edge = 𝟙 _ := by
  have constant := sAr_eq_A φ hV (ss _ (hV v)) 0 0 le_rfl edge
  refine arrow_eq (constant.symm.trans ?_)
  exact congrArg Arrow.mk
    ((φ.app _ (ss _ (hV v))).map_id 0)

theorem sA_comp (u v w : Fin (d + 1))
    (huv : u ≤ v) (hvw : v ≤ w)
    (tri : stdSimplex.objMk
        (SimplexCategory.mkOfLeComp u v w huv hvw).toOrderHom ∈
      S.obj (op ⦋2⦌))
    (e₁ e₂ e₃) :
    sA φ hV u v huv e₁ ≫ sA φ hV v w hvw e₂ =
      sA φ hV u w (huv.trans hvw) e₃ := by
  let t := ss _ tri
  have left := sAr_eq_A φ hV t 0 1 (by decide) e₁
  have right := sAr_eq_A φ hV t 1 2 (by decide) e₂
  have whole := sAr_eq_A φ hV t 0 2 (by decide) e₃
  have functorial := congrArg Arrow.mk
    ((φ.app _ t).map_comp
      (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
  refine arrow_eq
    ((arrow_comp _ _ _ _ left.symm right.symm).trans ?_)
  exact functorial.symm.trans whole

theorem sA_congr {v v' w w' : Fin (d + 1)}
    (hv : v = v') (hw : w = w')
    (le edge le' edge') :
    Arrow.mk (sA φ hV v w le edge) =
      Arrow.mk (sA φ hV v' w' le' edge') := by
  subst hv
  subst hw
  rfl

theorem mem_face {m : ℕ}
    (s : (S : SSet.{0}) _⦋m⦌)
    (i j : Fin (m + 1)) (hij : i ≤ j) :
    stdSimplex.objMk
        (SimplexCategory.mkOfLe (s.1 i) (s.1 j)
          (stdSimplex.monotone_apply s.1 hij)).toOrderHom ∈
      S.obj (op ⦋1⦌) := by
  convert ((S : SSet.{0}).map
    (SimplexCategory.mkOfLe i j hij).op s).2 using 1
  refine DFunLike.ext _ _ fun x => ?_
  fin_cases x <;> rfl

end Sub

section Realize
variable {D E : Type}
variable [Category.{0} D] [Category.{0} E]

theorem composable_ext {m : ℕ}
    {U V : ComposableArrows D m}
    (same : ∀ i j (hij : i ≤ j),
      Arrow.mk (U.map (homOfLE hij)) =
        Arrow.mk (V.map (homOfLE hij))) :
    U = V := by
  refine CategoryTheory.Functor.ext
    (fun i => congrArg Arrow.left (same i i le_rfl))
    (fun i j θ => ?_)
  obtain ⟨_, _, e⟩ :=
    (Arrow.mk_eq_mk_iff _ _).1 (same i j (leOfHom θ))
  exact e

theorem arrow_idx {m : ℕ}
    (U : ComposableArrows D m)
    {i i' j j' : Fin (m + 1)}
    (hi : i = i') (hj : j = j')
    (hij : i ≤ j) (hij' : i' ≤ j') :
    Arrow.mk (U.map (homOfLE hij)) =
      Arrow.mk (U.map (homOfLE hij')) := by
  subst hi
  subst hj
  rfl

theorem arrow_comp_eqToHom {a b b' : D}
    (ψ : a ⟶ b) (e : b = b') :
    Arrow.mk (ψ ≫ eqToHom e) =
      Arrow.mk ψ := by
  subst e
  simp only [eqToHom_refl, Category.comp_id]

theorem realize {d : ℕ}
    {S : (Δ[d] : SSet.{0}).Subcomplex}
    (κ : (S : SSet.{0}) ⟶ nerve D)
    (hv)
    (U : ComposableArrows D d)
    (fits : ∀ v w hvw edge,
      Arrow.mk (U.map (homOfLE hvw)) =
        Arrow.mk (sA κ hv v w hvw edge)) :
    S.ι ≫ SSet.yonedaEquiv.symm U =
      κ := by
  ext ⟨c⟩ s
  induction c using SimplexCategory.rec with
  | _ c =>
    change (_ : ComposableArrows D c) = _
    refine composable_ext fun i j hij => ?_
    exact (fits _ _ _ (mem_face s i j hij)).trans
      (sAr_eq_A κ hv s i j hij _).symm

theorem realize_base (Q : D ⥤ E) {m : ℕ}
    (U : ComposableArrows D m)
    (V : ComposableArrows E m)
    (over : ∀ i j (hij : i ≤ j),
      Arrow.mk (Q.map (U.map (homOfLE hij))) =
        Arrow.mk (V.map (homOfLE hij))) :
    SSet.yonedaEquiv.symm U ≫ nerveMap Q =
      SSet.yonedaEquiv.symm V := by
  apply SSet.yonedaEquiv.injective
  simp only [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change (_ : ComposableArrows E m) = _
  refine composable_ext fun x y hxy => ?_
  exact over x y hxy

theorem realize_delta {k : ℕ}
    (U : ComposableArrows D (k + 2))
    (V : ComposableArrows D (k + 1))
    (agree : ∀ (i j : Fin (k + 2)) (hij : i ≤ j),
      Arrow.mk (U.map
          (homOfLE (Fin.castSucc_le_castSucc_iff.2 hij))) =
        Arrow.mk (V.map (homOfLE hij))) :
    stdSimplex.δ (Fin.last (k + 2)) ≫
        (SSet.yonedaEquiv
          (X := nerve D) (n := ⦋k + 2⦌)).symm U =
      (SSet.yonedaEquiv
        (X := nerve D) (n := ⦋k + 1⦌)).symm V := by
  apply SSet.yonedaEquiv.injective
  simp only [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change (_ : ComposableArrows D (k + 1)) = _
  refine composable_ext fun x y hxy => ?_
  have onFace := agree x y hxy
  exact (arrow_idx U
    (Fin.succAbove_last_apply x)
    (Fin.succAbove_last_apply y) _ _).trans onFace

end Realize

section RelLim
variable {D E : Type}
variable [Category.{0} D] [Category.{0} E]
variable (P : D ⥤ E)

/-- `x`, with the projections `p i : x ⟶ X i`, is a product of the `X i` relative to `P`: given
maps `w ⟶ X i` and a map `P w ⟶ P x` compatible with them, there is exactly one map `w ⟶ x`
inducing both. -/
def IsRelProd {n : ℕ} {x : D}
    {X : Fin n → D}
    (p : ∀ i, x ⟶ X i) : Prop :=
  ∀ (w : D) (θ : P.obj w ⟶ P.obj x)
    (g : ∀ i, w ⟶ X i),
    (∀ i, P.map (g i) = θ ≫ P.map (p i)) →
      ∃! m : w ⟶ x,
        P.map m = θ ∧ ∀ i, m ≫ p i = g i

theorem mem_bd {k m : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋k + 1⦌) (v : Fin (k + 2))
    (miss : ∀ i, θ.toOrderHom i ≠ v) :
    stdSimplex.objMk θ.toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋m⦌) := by
  refine (mem_boundary_iff_notMem_range _).2 ⟨v, ?_⟩
  rintro ⟨i, hi⟩
  exact miss i hi

theorem mem_hn {k m : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋k + 2⦌) (v : Fin (k + 3))
    (hv : v ≠ Fin.last _)
    (miss : ∀ i, θ.toOrderHom i ≠ v) :
    stdSimplex.objMk θ.toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋m⦌) := by
  refine (mem_horn_iff_notMem_range _ _).2 ⟨v, hv, ?_⟩
  rintro ⟨i, hi⟩
  exact miss i hi

theorem hVB (k : ℕ)
    (v : Fin (k + 2)) :
    stdSimplex.objMk
        (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ v).toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋0⦌) := by
  rcases eq_or_ne v 0 with zero | nonzero
  · refine mem_bd _ (Fin.last _) fun i hit => ?_
    change v = _ at hit
    exact absurd (zero.symm.trans hit)
      (by simp [Fin.ext_iff])
  · refine mem_bd _ 0 fun i hit => ?_
    exact nonzero hit

theorem hVH (k : ℕ)
    (v : Fin (k + 3)) :
    stdSimplex.objMk
        (SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ v).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋0⦌) := by
  rcases eq_or_ne v 0 with zero | nonzero
  · refine mem_hn _ 1 (by simp [Fin.ext_iff]) fun i hit => ?_
    change v = _ at hit
    exact absurd (zero.symm.trans hit)
      (by simp [Fin.ext_iff])
  · refine mem_hn _ 0 (by simp [Fin.ext_iff]) fun i hit => ?_
    exact nonzero hit

theorem hmBself {k : ℕ}
    (v : Fin (k + 2)) :
    stdSimplex.objMk
        (SimplexCategory.mkOfLe v v le_rfl).toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋1⦌) := by
  rcases eq_or_ne v 0 with zero | nonzero
  · refine mem_bd _ (Fin.last _) fun i hit => ?_
    have top : v = Fin.last _ := by
      fin_cases i <;> exact hit
    exact absurd (zero.symm.trans top)
      (by simp [Fin.ext_iff])
  · refine mem_bd _ 0 fun i hit => nonzero ?_
    fin_cases i <;> exact hit

theorem hmHself {k : ℕ}
    (v : Fin (k + 3)) :
    stdSimplex.objMk
        (SimplexCategory.mkOfLe v v le_rfl).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := by
  rcases eq_or_ne v 0 with zero | nonzero
  · refine mem_hn _ 1 (by simp [Fin.ext_iff]) fun i hit => ?_
    have one : v = 1 := by
      fin_cases i <;> exact hit
    exact absurd (zero.symm.trans one)
      (by simp [Fin.ext_iff])
  · refine mem_hn _ 0 (by simp [Fin.ext_iff])
      fun i hit => nonzero ?_
    fin_cases i <;> exact hit

/-- The combinatorial core of `isDiscreteRelativeLimit_nerve`. Given a relative product cone `pr`,
a boundary `bd` and horns `τ i` which extend it, there are compatible fillers lying over `B` and
the `H i`. -/
theorem relLim_core {r d : ℕ} {pt : D}
    {leg : Fin r → D}
    {pr : ∀ i, pt ⟶ leg i}
    (isProd : IsRelProd P pr)
    (bd : (∂Δ[d + 1] : SSet.{0}) ⟶ nerve D)
    (τ : Fin r →
      ((Λ[d + 2, Fin.last (d + 2)] : SSet.{0}) ⟶
        nerve D))
    (B : ComposableArrows E (d + 1))
    (H : Fin r → ComposableArrows E (d + 2))
    (apex : sV bd (hVB d) (Fin.last _) = pt)
    (lastEdge : ∀ i le edge,
      Arrow.mk (sA (τ i) (hVH d)
          (Fin.last (d + 1)).castSucc
          (Fin.last (d + 2)) le edge) =
        Arrow.mk (pr i))
    (sameFace : ∀ i (u v : Fin (d + 2)) le edge le' edge',
      Arrow.mk (sA (τ i) (hVH d)
          u.castSucc v.castSucc le' edge') =
        Arrow.mk (sA bd (hVB d) u v le edge))
    (overB : ∀ u v le edge,
      Arrow.mk (P.map (sA bd (hVB d) u v le edge)) =
        Arrow.mk (B.map (homOfLE le)))
    (overH : ∀ i u v le edge,
      Arrow.mk (P.map (sA (τ i) (hVH d) u v le edge)) =
        Arrow.mk ((H i).map (homOfLE le)))
    (faceH : ∀ i (u v : Fin (d + 2))
      (le : u ≤ v) (le' : u.castSucc ≤ v.castSucc),
      Arrow.mk ((H i).map (homOfLE le')) =
        Arrow.mk (B.map (homOfLE le))) :
    ∃ U : ComposableArrows D (d + 1),
      (∀ (u v : Fin (d + 2)) (le : u ≤ v) edge,
        Arrow.mk (U.map (homOfLE le)) =
          Arrow.mk (sA bd (hVB d) u v le edge)) ∧
      (∀ (u v : Fin (d + 2)) (le : u ≤ v),
        Arrow.mk (P.map (U.map (homOfLE le))) =
          Arrow.mk (B.map (homOfLE le))) ∧
      ∀ i, ∃ V : ComposableArrows D (d + 2),
        (∀ (u v : Fin (d + 3)) (le : u ≤ v) edge,
          Arrow.mk (V.map (homOfLE le)) =
            Arrow.mk (sA (τ i) (hVH d) u v le edge)) ∧
        (∀ (u v : Fin (d + 3)) (le : u ≤ v),
          Arrow.mk (P.map (V.map (homOfLE le))) =
            Arrow.mk ((H i).map (homOfLE le))) ∧
        ∀ (u v : Fin (d + 2)) (le : u ≤ v),
          Arrow.mk (V.map
              (homOfLE (Fin.castSucc_le_castSucc_iff.2 le))) =
            Arrow.mk (U.map (homOfLE le)) := by
  set top := Fin.last (d + 1)
  set vx := sV bd (hVB d)
  -- how the vertices `0`, `d + 1` and `d + 2` sit in `Δ[d + 2]`
  have top_ne : top.castSucc ≠ Fin.last (d + 2) :=
    Fin.castSucc_ne_last top
  have zero_ne_top : (0 : Fin (d + 3)) ≠ top.castSucc := by
    intro e
    simp [Fin.ext_iff, top] at e
  have zero_ne_last : (0 : Fin (d + 3)) ≠ Fin.last _ := by
    intro e
    simp [Fin.ext_iff] at e
  have under : ∀ v : Fin (d + 3),
      v ≠ Fin.last _ → v ≠ top.castSucc →
        v < top.castSucc := by
    intro v vl vt
    obtain ⟨w, rfl⟩ := Fin.exists_castSucc_eq.2 vl
    have small : w < top :=
      Fin.lt_last_iff_ne_last.2 fun e =>
        vt (congrArg Fin.castSucc e)
    exact Fin.castSucc_lt_castSucc_iff.2 small
  have early : ∀ v : Fin (d + 3),
      v ≤ top.castSucc → v ≠ Fin.last _ := by
    intro v hv e
    exact top_ne
      (le_antisymm (Fin.le_last _) (e.symm.le.trans hv))
  -- simplices of the boundary which avoid the last vertex
  have bdEdge : ∀ (u v : Fin (d + 2)) (huv : u ≤ v),
      v ≠ top →
        stdSimplex.objMk
            (SimplexCategory.mkOfLe u v huv).toOrderHom ∈
          (boundary.{0} (d + 1)).obj (op ⦋1⦌) := by
    intro u v huv vt
    have small : v < top := Fin.lt_last_iff_ne_last.2 vt
    refine mem_bd _ top fun l => ?_
    fin_cases l
    exacts [(huv.trans_lt small).ne, vt]
  have bdTri : ∀ (u v w : Fin (d + 2))
      (huv : u ≤ v) (hvw : v ≤ w),
      w ≠ top →
        stdSimplex.objMk
            (SimplexCategory.mkOfLeComp u v w huv hvw).toOrderHom ∈
          (boundary.{0} (d + 1)).obj (op ⦋2⦌) := by
    intro u v w huv hvw wt
    have small : w < top := Fin.lt_last_iff_ne_last.2 wt
    refine mem_bd _ top fun l => ?_
    fin_cases l
    exacts [((huv.trans hvw).trans_lt small).ne,
      (hvw.trans_lt small).ne, wt]
  -- simplices of the horn; `m` is a vertex they avoid
  have hornEdge : ∀ (u v : Fin (d + 3)) (huv : u ≤ v)
      (m : Fin (d + 3)),
      m ≠ Fin.last _ → m ≠ u → m ≠ v →
        stdSimplex.objMk
            (SimplexCategory.mkOfLe u v huv).toOrderHom ∈
          (horn.{0} (d + 2) (Fin.last _)).obj (op ⦋1⦌) := by
    intro u v huv m ml mu mv
    refine mem_hn _ m ml fun l => ?_
    fin_cases l
    exacts [mu.symm, mv.symm]
  have hornTri : ∀ (u v w : Fin (d + 3))
      (huv : u ≤ v) (hvw : v ≤ w) (m : Fin (d + 3)),
      m ≠ Fin.last _ → m ≠ u → m ≠ v → m ≠ w →
        stdSimplex.objMk
            (SimplexCategory.mkOfLeComp u v w huv hvw).toOrderHom ∈
          (horn.{0} (d + 2) (Fin.last _)).obj (op ⦋2⦌) := by
    intro u v w huv hvw m ml mu mv mw
    refine mem_hn _ m ml fun l => ?_
    fin_cases l
    exacts [mu.symm, mv.symm, mw.symm]
  have toLast : ∀ u : Fin (d + 3),
      stdSimplex.objMk
          (SimplexCategory.mkOfLe u (Fin.last _)
            (Fin.le_last _)).toOrderHom ∈
        (horn.{0} (d + 2) (Fin.last _)).obj (op ⦋1⦌) := by
    intro u
    rcases eq_or_ne u top.castSucc with e | ne
    · exact hornEdge u (Fin.last _) (Fin.le_last _) 0
        zero_ne_last (fun z => zero_ne_top (z.trans e))
        zero_ne_last
    · exact hornEdge u (Fin.last _) (Fin.le_last _)
        top.castSucc top_ne ne.symm top_ne
  have offTop : ∀ (u v : Fin (d + 3)) (huv : u ≤ v),
      v ≠ top.castSucc →
        stdSimplex.objMk
            (SimplexCategory.mkOfLe u v huv).toOrderHom ∈
          (horn.{0} (d + 2) (Fin.last _)).obj (op ⦋1⦌) := by
    intro u v huv vt
    by_cases vl : v = Fin.last _
    · subst vl
      exact toLast u
    · have small := under v vl vt
      exact hornEdge u v huv top.castSucc top_ne
        (huv.trans_lt small).ne' small.ne'
  -- comparison of the objects
  have objB : ∀ v, P.obj (vx v) = B.obj v := by
    intro v
    have e := overB v v le_rfl (hmBself v)
    exact congrArg Arrow.left e
  have objH : ∀ i v,
      vx v = sV (τ i) (hVH d) v.castSucc := by
    intro i v
    have e := sameFace i v v le_rfl (hmBself v)
      le_rfl (hmHself _)
    exact (congrArg Arrow.left e).symm
  have objLeg : ∀ i,
      sV (τ i) (hVH d) (Fin.last _) = leg i := by
    intro i
    have e := lastEdge i (Fin.le_last _) (toLast _)
    exact congrArg Arrow.right e
  have objTop : ∀ i,
      sV (τ i) (hVH d) top.castSucc = pt := by
    intro i
    have e := lastEdge i (Fin.le_last _) (toLast _)
    exact congrArg Arrow.left e
  have mapCut : ∀ (m : ℕ) (F : ComposableArrows E m)
      (u v w : Fin (m + 1)) (huv : u ≤ v) (hvw : v ≤ w),
      Arrow.mk (F.map (homOfLE (huv.trans hvw))) =
        Arrow.mk
          (F.map (homOfLE huv) ≫ F.map (homOfLE hvw)) := by
    intro m F u v w huv hvw
    exact congrArg Arrow.mk
      (F.map_comp (homOfLE huv) (homOfLE hvw))
  -- every vertex carries a cone over the legs, together with its shadow in `E`
  let cone : ∀ v i, vx v ⟶ leg i := fun v i =>
    eqToHom (objH i v) ≫
      sA (τ i) (hVH d) v.castSucc (Fin.last _)
          (Fin.le_last _) (toLast _) ≫
        eqToHom (objLeg i)
  let base : ∀ v, P.obj (vx v) ⟶ P.obj pt := fun v =>
    eqToHom (objB v) ≫
      B.map (homOfLE (Fin.le_last v)) ≫
        eqToHom ((objB top).symm.trans (congrArg P.obj apex))
  have cone_over : ∀ v i,
      P.map (cone v i) = base v ≫ P.map (pr i) := by
    intro v i
    refine arrow_eq
      ((arrow_map P (arrow_conj _ _ _)).trans
        ((overH i _ _ _ _).trans ?_))
    refine (mapCut _ (H i)
      v.castSucc top.castSucc (Fin.last _)
      (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last v))
      (Fin.le_last _)).trans ?_
    exact arrow_comp _ _ _ _
      ((faceH i v top (Fin.le_last v) _).trans
        (arrow_conj _ _ _).symm)
      ((overH i top.castSucc (Fin.last _)
          (Fin.le_last _) (toLast _)).symm.trans
        (arrow_map P
          (lastEdge i (Fin.le_last _) (toLast _))))
  -- edges of the boundary carry cones to cones
  have slide : ∀ (u v : Fin (d + 2)) (huv : u ≤ v) edge i,
      sA bd (hVB d) u v huv edge ≫ cone v i =
        cone u i := by
    intro u v huv edge i
    obtain ⟨m, miss⟩ :=
      (mem_boundary_iff_notMem_range _).1 edge
    have mu : m.castSucc ≠ u.castSucc := fun e =>
      miss ⟨0, (Fin.castSucc_injective _ e).symm⟩
    have mv : m.castSucc ≠ v.castSucc := fun e =>
      miss ⟨1, (Fin.castSucc_injective _ e).symm⟩
    have ml : m.castSucc ≠ Fin.last (d + 2) :=
      Fin.castSucc_ne_last m
    have onHorn := sameFace i u v huv edge
      (Fin.castSucc_le_castSucc_iff.2 huv)
      (hornEdge _ _ _ m.castSucc ml mu mv)
    refine arrow_eq
      ((arrow_comp _ _ _ _ onHorn.symm
        (arrow_conj _ _ _)).trans ?_)
    refine (congrArg Arrow.mk
      (sA_comp _ _ _ _ _ _ _
        (hornTri _ _ _ _ _ m.castSucc ml mu mv ml)
        _ _ (toLast _))).trans ?_
    exact (arrow_conj _ _ _).symm
  have cone_top : ∀ i,
      Arrow.mk (pr i) = Arrow.mk (cone top i) := by
    intro i
    have e := lastEdge i (Fin.le_last _) (toLast _)
    exact e.symm.trans (arrow_conj _ _ _).symm
  -- arrows into the last vertex come from the universal property
  choose fac facSpec using fun v =>
    isProd (vx v) (base v) (cone v) (cone_over v)
  have fac_eq : ∀ v edge,
      fac v =
        sA bd (hVB d) v top (Fin.le_last v) edge ≫
          eqToHom apex := by
    intro v edge
    refine ((facSpec v).2 _ ⟨?_, fun i => ?_⟩).symm
    · refine arrow_eq
        ((arrow_map P (arrow_comp_eqToHom _ _)).trans ?_)
      exact (overB _ _ _ _).trans (arrow_conj _ _ _).symm
    · refine arrow_eq
        ((arrow_comp _ _ _ _
          (arrow_comp_eqToHom
            (sA bd (hVB d) v top (Fin.le_last v) edge) apex)
          (cone_top i)).trans ?_)
      exact congrArg Arrow.mk
        (slide v top (Fin.le_last v) edge i)
  let mor : ∀ u v : Fin (d + 2),
      u ≤ v → (vx u ⟶ vx v) := fun u v huv =>
    if vt : v = top then
      fac u ≫
        eqToHom (apex.symm.trans (congrArg vx vt.symm))
    else
      sA bd (hVB d) u v huv (bdEdge u v huv vt)
  have mor_top : ∀ u huv,
      Arrow.mk (mor u top huv) = Arrow.mk (fac u) := by
    intro u huv
    simp only [mor]
    rw [dif_pos trivial]
    exact arrow_comp_eqToHom (fac u) _
  have mor_low : ∀ u v huv (vt : v ≠ top),
      mor u v huv =
        sA bd (hVB d) u v huv (bdEdge u v huv vt) := by
    intro u v huv vt
    simp only [mor]
    rw [dif_neg vt]
  have mor_id : ∀ v, mor v v le_rfl = 𝟙 _ := by
    intro v
    by_cases vt : v = top
    · subst vt
      refine arrow_eq ((mor_top _ _).trans ?_)
      refine (congrArg Arrow.mk
        (fac_eq _ (hmBself _))).trans ?_
      refine (arrow_comp_eqToHom _ _).trans ?_
      exact congrArg Arrow.mk (sA_self _ _ _ _)
    · exact (mor_low v v le_rfl vt).trans (sA_self _ _ _ _)
  have mor_comp : ∀ (u v w : Fin (d + 2))
      (huv : u ≤ v) (hvw : v ≤ w),
      mor u w (huv.trans hvw) =
        mor u v huv ≫ mor v w hvw := by
    intro u v w huv hvw
    by_cases wt : w = top
    · subst wt
      by_cases vt : v = top
      · subst vt
        rw [mor_id, Category.comp_id]
      · have glue :
            sA bd (hVB d) u v huv (bdEdge u v huv vt) ≫
                fac v =
              fac u := by
          refine (facSpec u).2 _ ⟨?_, fun i => ?_⟩
          · rw [P.map_comp, (facSpec v).1.1]
            refine arrow_eq
              ((arrow_comp _ _ _ _ (overB _ _ _ _)
                (arrow_conj _ _ _)).trans ?_)
            exact (mapCut _ B u v top huv
              (Fin.le_last v)).symm.trans
                (arrow_conj _ _ _).symm
          · rw [Category.assoc, (facSpec v).1.2 i]
            exact slide u v huv _ i
        rw [mor_low u v huv vt]
        refine arrow_eq ((mor_top u _).trans ?_)
        refine (congrArg Arrow.mk glue.symm).trans ?_
        exact arrow_comp _ _ _ _ rfl (mor_top v hvw).symm
    · have vt : v ≠ top :=
        (lt_of_le_of_lt hvw
          (Fin.lt_last_iff_ne_last.2 wt)).ne
      rw [mor_low u w _ wt, mor_low u v huv vt,
        mor_low v w hvw wt]
      exact (sA_comp _ _ _ _ _ huv hvw
        (bdTri u v w huv hvw wt) _ _ _).symm
  let whole : ComposableArrows D (d + 1) :=
    { obj := vx
      map := fun {p q} θ => mor p q (leOfHom θ)
      map_id := mor_id
      map_comp := fun {p q s} θ ψ =>
        mor_comp p q s (leOfHom θ) (leOfHom ψ) }
  have whole_bd : ∀ (u v : Fin (d + 2)) (huv : u ≤ v) edge,
      Arrow.mk (whole.map (homOfLE huv)) =
        Arrow.mk (sA bd (hVB d) u v huv edge) := by
    intro u v huv edge
    change Arrow.mk (mor u v huv) = _
    by_cases vt : v = top
    · subst vt
      refine (mor_top _ _).trans ?_
      exact (congrArg Arrow.mk (fac_eq u edge)).trans
        (arrow_comp_eqToHom _ _)
    · rw [mor_low u v huv vt]
  have whole_over : ∀ (u v : Fin (d + 2)) (huv : u ≤ v),
      Arrow.mk (P.map (whole.map (homOfLE huv))) =
        Arrow.mk (B.map (homOfLE huv)) := by
    intro u v huv
    change Arrow.mk (P.map (mor u v huv)) = _
    by_cases vt : v = top
    · subst vt
      refine (arrow_map P (mor_top _ _)).trans ?_
      exact (congrArg Arrow.mk (facSpec u).1.1).trans
        (arrow_conj _ _ _)
    · rw [mor_low u v huv vt]
      exact overB _ _ _ _
  refine ⟨whole, whole_bd, whole_over, fun i => ?_⟩
  -- with `whole` as its missing face, the horn `τ i` becomes a full simplex
  let wx := sV (τ i) (hVH d)
  let fil : ∀ u v : Fin (d + 3),
      u ≤ v → (wx u ⟶ wx v) := fun u v huv =>
    if vt : v = top.castSucc then
      eqToHom
          ((congrArg wx (Fin.castSucc_castPred u
              (early u (huv.trans vt.le)))).symm.trans
            (objH i _).symm) ≫
        fac (u.castPred (early u (huv.trans vt.le))) ≫
          eqToHom
            ((objTop i).symm.trans (congrArg wx vt.symm))
    else
      sA (τ i) (hVH d) u v huv (offTop u v huv vt)
  have fil_top : ∀ u huv,
      Arrow.mk (fil u top.castSucc huv) =
        Arrow.mk (fac (u.castPred (early u huv))) := by
    intro u huv
    simp only [fil]
    rw [dif_pos trivial]
    exact arrow_conj _ _ _
  have fil_low : ∀ u v huv (vt : v ≠ top.castSucc),
      fil u v huv =
        sA (τ i) (hVH d) u v huv (offTop u v huv vt) := by
    intro u v huv vt
    simp only [fil]
    rw [dif_neg vt]
  have fil_face : ∀ (u v : Fin (d + 2)) (huv : u ≤ v)
      (up : u.castSucc ≤ v.castSucc),
      Arrow.mk (fil u.castSucc v.castSucc up) =
        Arrow.mk (mor u v huv) := by
    intro u v huv up
    by_cases vt : v = top
    · subst vt
      refine (fil_top _ _).trans
        (Eq.trans ?_ (mor_top u huv).symm)
      rw [Fin.castPred_castSucc]
    · have vt' : v.castSucc ≠ top.castSucc := fun e =>
        vt (Fin.castSucc_injective _ e)
      rw [fil_low _ _ _ vt', mor_low u v huv vt]
      exact sameFace i u v huv _ up _
  have fil_id : ∀ u, fil u u le_rfl = 𝟙 _ := by
    intro u
    by_cases ul : u = Fin.last _
    · have ut : u ≠ top.castSucc := fun e =>
        top_ne (e.symm.trans ul)
      exact (fil_low u u le_rfl ut).trans (sA_self _ _ _ _)
    · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 ul
      refine arrow_eq
        ((fil_face a a le_rfl le_rfl).trans ?_)
      refine (congrArg Arrow.mk (mor_id a)).trans ?_
      exact congrArg (fun z : D => Arrow.mk (𝟙 z)) (objH i a)
  have fil_comp : ∀ (u v w : Fin (d + 3))
      (huv : u ≤ v) (hvw : v ≤ w),
      fil u w (huv.trans hvw) =
        fil u v huv ≫ fil v w hvw := by
    intro u v w huv hvw
    by_cases wl : w = Fin.last _
    · subst wl
      by_cases vl : v = Fin.last _
      · subst vl
        rw [fil_id, Category.comp_id]
      · rw [fil_low u _ _ top_ne.symm,
          fil_low v _ hvw top_ne.symm]
        by_cases vt : v = top.castSucc
        · subst vt
          refine arrow_eq (Eq.symm ?_)
          refine (arrow_comp _ _ _ _
            (fil_top u huv) (lastEdge i _ _)).trans ?_
          refine (congrArg Arrow.mk
            ((facSpec (u.castPred (early u huv))).1.2 i)).trans
              ((arrow_conj _ _ _).trans ?_)
          exact sA_congr (τ i) (hVH d)
            (Fin.castSucc_castPred _ _) rfl _ _ _ _
        · have small := under v vl vt
          rw [fil_low u v huv vt]
          exact (sA_comp _ _ _ _ _ huv hvw
            (hornTri _ _ _ _ _ top.castSucc top_ne
              (huv.trans_lt small).ne' small.ne' top_ne)
            _ _ _).symm
    · have vl : v ≠ Fin.last _ := fun e =>
        wl (le_antisymm (Fin.le_last _)
          (e.symm.le.trans hvw))
      have ul : u ≠ Fin.last _ := fun e =>
        wl (le_antisymm (Fin.le_last _)
          (e.symm.le.trans (huv.trans hvw)))
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 ul
      obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 vl
      obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 wl
      have ab : a ≤ b := Fin.castSucc_le_castSucc_iff.1 huv
      have bc : b ≤ c := Fin.castSucc_le_castSucc_iff.1 hvw
      refine arrow_eq
        ((fil_face a c (ab.trans bc) _).trans ?_)
      rw [mor_comp a b c ab bc]
      exact arrow_comp _ _ _ _
        (fil_face a b ab huv).symm
        (fil_face b c bc hvw).symm
  let filled : ComposableArrows D (d + 2) :=
    { obj := wx
      map := fun {p q} θ => fil p q (leOfHom θ)
      map_id := fil_id
      map_comp := fun {p q s} θ ψ =>
        fil_comp p q s (leOfHom θ) (leOfHom ψ) }
  refine ⟨filled, fun u v huv edge => ?_,
    fun u v huv => ?_,
    fun u v huv => fil_face u v huv _⟩
  · change Arrow.mk (fil u v huv) = _
    by_cases vt : v = top.castSucc
    · subst vt
      obtain ⟨m, ml, miss⟩ :=
        (mem_horn_iff_notMem_range _ _).1 edge
      obtain ⟨a, rfl⟩ :=
        Fin.exists_castSucc_eq.2 (early u huv)
      obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 ml
      have low := mem_bd
        (SimplexCategory.mkOfLe a top (Fin.le_last a)) b
        fun l => by
          fin_cases l
          exacts [
            fun hit => miss ⟨0, congrArg Fin.castSucc hit⟩,
            fun hit => miss ⟨1, congrArg Fin.castSucc hit⟩]
      refine (fil_face a top (Fin.le_last a) huv).trans ?_
      exact (whole_bd a top _ low).trans
        (sameFace i a top _ low _ edge).symm
    · rw [fil_low u v huv vt]
  · change Arrow.mk (P.map (fil u v huv)) = _
    by_cases vt : v = top.castSucc
    · subst vt
      obtain ⟨a, rfl⟩ :=
        Fin.exists_castSucc_eq.2 (early u huv)
      refine (arrow_map P
        (fil_face a top (Fin.le_last a) huv)).trans ?_
      exact (whole_over a top (Fin.le_last a)).trans
        (faceH i a top (Fin.le_last a) huv).symm
    · rw [fil_low u v huv vt]
      exact overH _ _ _ _ _

theorem up_cancel {S T : SSet.{0}}
    {a b : S ⟶ T}
    (e : a ≫ up T = b ≫ up T) :
    a = b := by
  calc
    a = (a ≫ up T) ≫ down T := by
      simp only [Category.assoc, up_down, Category.comp_id]
    _ = (b ≫ up T) ≫ down T := by rw [e]
    _ = b := by
      simp only [Category.assoc, up_down, Category.comp_id]

set_option maxHeartbeats 1000000
in
/-- The nerve of a product cone relative to `P` is a `p`-limit cone. -/
theorem isDiscreteRelativeLimit_nerve {n : ℕ}
    {a : D} {T : Fin n → D}
    (leg : ∀ i, a ⟶ T i)
    (prod : IsRelProd P leg) :
    IsDiscreteRelativeLimit
      (nerveMap P ≫ up (nerve E))
      (ComposableArrows.mk₀ a)
      (fun i => ComposableArrows.mk₁ (leg i)) := by
  intro m bd τ b₀ b vert edge face onBd onHorn onFace
  -- the simplices of the base come from strings of arrows in `E`
  obtain ⟨B, rfl⟩ :
      ∃ B, SSet.yonedaEquiv.symm B ≫ up (nerve E) = b₀ := by
    refine ⟨SSet.yonedaEquiv (b₀ ≫ down _), ?_⟩
    rw [Equiv.symm_apply_apply,
      Category.assoc, down_up,
      Category.comp_id]
  have strings : ∀ i : Fin n,
      ∃ H, SSet.yonedaEquiv.symm H ≫ up (nerve E) = b i := by
    intro i
    refine ⟨SSet.yonedaEquiv (b i ≫ down _), ?_⟩
    rw [Equiv.symm_apply_apply,
      Category.assoc, down_up,
      Category.comp_id]
  choose H hH using strings
  obtain rfl :
      b = fun i => SSet.yonedaEquiv.symm (H i) ≫ up (nerve E) :=
    funext fun i => (hH i).symm
  -- cancel the universe lift in the three compatibilities
  have bdB : ∂Δ[m + 1].ι ≫ SSet.yonedaEquiv.symm B =
      bd ≫ nerveMap P :=
    up_cancel (by
      simpa only [Category.assoc] using onBd)
  have hornH : ∀ i,
      Λ[m + 2, Fin.last (m + 2)].ι ≫
          SSet.yonedaEquiv.symm (H i) =
        τ i ≫ nerveMap P := fun i =>
    up_cancel (by
      simpa only [Category.assoc] using onHorn i)
  have faceH : ∀ i,
      stdSimplex.δ (Fin.last (m + 2)) ≫
          SSet.yonedaEquiv.symm (H i) =
        SSet.yonedaEquiv.symm B := fun i =>
    up_cancel (by
      simpa only [Category.assoc] using onFace i)
  -- the last face of each `H i` is `B`, arrow by arrow
  have cutH : ∀ i (p q : Fin (m + 2)) (pq : p ≤ q)
      (pq' : p.castSucc ≤ q.castSucc),
      Arrow.mk ((H i).map (homOfLE pq')) =
        Arrow.mk (B.map (homOfLE pq)) := by
    intro i p q pq pq'
    have e := congrArg SSet.yonedaEquiv (faceH i)
    simp only [SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply] at e
    exact (arrow_idx (H i)
      (Fin.succAbove_last_apply p).symm
      (Fin.succAbove_last_apply q).symm
      pq' _).trans
        (congrArg
          (fun z : ComposableArrows E (m + 1) =>
            Arrow.mk (z.map (homOfLE pq))) e)
  -- boundary and horns lie over the simplices of the base
  have overB : ∀ p q pq mem,
      Arrow.mk (P.map (sA bd (hVB m) p q pq mem)) =
        Arrow.mk (B.map (homOfLE pq)) := by
    intro p q pq mem
    refine (arrow_map P
      (sAr_eq_A bd (hVB m) (ss _ mem) 0 1
        (Fin.zero_le 1) mem).symm).trans ?_
    exact congrArg
      (fun ψ : (∂Δ[m + 1] : SSet.{0}) ⟶ nerve E =>
        Arrow.mk
          ((ψ.app _ (ss _ mem) : ComposableArrows E 1).map
            (homOfLE (Fin.zero_le 1))))
      bdB.symm
  have overH : ∀ i p q pq mem,
      Arrow.mk (P.map (sA (τ i) (hVH m) p q pq mem)) =
        Arrow.mk ((H i).map (homOfLE pq)) := by
    intro i p q pq mem
    refine (arrow_map P
      (sAr_eq_A (τ i) (hVH m) (ss _ mem) 0 1
        (Fin.zero_le 1) mem).symm).trans ?_
    exact congrArg
      (fun ψ : (Λ[m + 2, Fin.last (m + 2)] : SSet.{0}) ⟶
          nerve E =>
        Arrow.mk
          ((ψ.app _ (ss _ mem) : ComposableArrows E 1).map
            (homOfLE (Fin.zero_le 1))))
      (hornH i).symm
  -- the cone point and its legs
  have apex : sV bd (hVB m) (Fin.last _) = a :=
    congrArg (fun z : ComposableArrows D 0 => z.obj 0)
      (vert _ (stdSimplex.obj₀Equiv.injective (by
        rw [Equiv.apply_symm_apply]
        rfl)))
  have legs : ∀ i pq mem,
      Arrow.mk
          (sA (τ i) (hVH m) (Fin.last (m + 1)).castSucc
            (Fin.last (m + 2)) pq mem) =
        Arrow.mk (leg i) := by
    intro i pq mem
    have value :
        (τ i).app _ (ss _ mem) =
          ComposableArrows.mk₁ (leg i) := by
      refine Eq.trans ?_ (edge i)
      congr 1
      exact Subtype.ext (DFunLike.ext _ _ fun v => by
        fin_cases v
        all_goals rfl)
    refine (sAr_eq_A (τ i) (hVH m) (ss _ mem) 0 1
      (Fin.zero_le 1) mem).symm.trans ?_
    exact congrArg
      (fun z : ComposableArrows D 1 =>
        Arrow.mk (z.map (homOfLE (Fin.zero_le 1))))
      value
  -- all horns share the boundary `bd` on their last face
  have shared : ∀ i (p q : Fin (m + 2)) pq mem pq' mem',
      Arrow.mk
          (sA (τ i) (hVH m) p.castSucc q.castSucc pq' mem') =
        Arrow.mk (sA bd (hVB m) p q pq mem) := by
    intro i p q pq mem pq' mem'
    have pushed :
        (stdSimplex.δ (Fin.last (m + 2))).app _ (ss _ mem).1 =
          stdSimplex.objMk
            (SimplexCategory.mkOfLe
              p.castSucc q.castSucc pq').toOrderHom :=
      DFunLike.ext _ _ fun v => by
        fin_cases v
        all_goals exact Fin.succAbove_last_apply _
    exact (sAr_eq_A (τ i) (hVH m) (ss _ mem') 0 1
      (Fin.zero_le 1) mem').symm.trans
        ((congrArg
          (fun z : ComposableArrows D 1 =>
            Arrow.mk (z.map (homOfLE (Fin.zero_le 1))))
          (face i _ (ss _ mem) (ss _ mem')
            pushed.symm)).trans
          (sAr_eq_A bd (hVB m) (ss _ mem) 0 1
            (Fin.zero_le 1) mem))
  obtain ⟨W, extW, overW, fillers⟩ :=
    relLim_core P prod bd τ B H
      apex legs shared overB overH cutH
  refine ⟨SSet.yonedaEquiv.symm W,
    realize bd (hVB m) W extW, ?_, fun i => ?_⟩
  · rw [← Category.assoc, realize_base P W B overW]
  · obtain ⟨V, extV, overV, cutV⟩ := fillers i
    refine ⟨SSet.yonedaEquiv.symm V,
      realize (τ i) (hVH m) V extV, ?_,
      realize_delta V W cutV⟩
    rw [← Category.assoc, realize_base P V (H i) overV]

end RelLim

end NerveTools

namespace ThinTools

/-- The vertex number `i` of a simplex `s`. -/
def vtx {A : SSet.{u}} {n : ℕ}
    (s : A _⦋n⦌) (i : Fin (n + 1)) :
    A _⦋0⦌ :=
  A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s

theorem vtx_app {S T : SSet.{u}}
    (φ : S ⟶ T) {n : ℕ}
    (s : S _⦋n⦌) (i : Fin (n + 1)) :
    φ.app _ (vtx s i) =
      vtx (φ.app _ s) i :=
  NatTrans.naturality_apply φ _ s

theorem vtx_map {S : SSet.{u}} {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (s : S _⦋n⦌) (i : Fin (m + 1)) :
    vtx (S.map θ.op s) i =
      vtx s (θ.toOrderHom i) := by
  simp only [vtx, ← op_comp,
    ← Functor.map_comp_apply,
    SimplexCategory.const_comp]

theorem vtx_zero {S : SSet.{u}}
    (v : S _⦋0⦌) (i : Fin 1) :
    vtx v i = v := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [vtx, SimplexCategory.const_eq_id,
    op_id, Functor.map_id_apply]

/-- The degenerate edge sitting at a vertex `v`. -/
def degEdge {A : SSet.{u}}
    (v : A _⦋0⦌) : A _⦋1⦌ :=
  A.map
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

theorem vtx_degEdge {S : SSet.{u}}
    (v : S _⦋0⦌) (i : Fin 2) :
    vtx (degEdge v) i = v :=
  (vtx_map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) v i).trans
    (vtx_zero v _)

theorem yonedaEquiv_symm_app_vtx
    {S : SSet.{u}} {n : ℕ}
    (s : S _⦋n⦌) (i : Fin (n + 1)) :
    (yonedaEquiv.symm s).app _
        (stdSimplex.obj₀Equiv.symm i) =
      vtx s i :=
  rfl

/-- `Q` is *separated* when every map into it is determined by its values on vertices. -/
def Sep (Q : SSet.{u}) : Prop :=
  ∀ ⦃S : SSet.{u}⦄ (φ ψ : S ⟶ Q),
    (∀ v : S _⦋0⦌, φ.app _ v = ψ.app _ v) →
      φ = ψ

theorem Sep.ext {Q : SSet.{u}}
    (hQ : Sep Q) {n : ℕ} {s t : Q _⦋n⦌}
    (same : ∀ i, vtx s i = vtx t i) :
    s = t := by
  have maps :
      SSet.yonedaEquiv.symm s =
        SSet.yonedaEquiv.symm t := by
    refine hQ _ _ fun w => ?_
    obtain ⟨i, rfl⟩ :=
      stdSimplex.obj₀Equiv.symm.surjective w
    exact same i
  exact SSet.yonedaEquiv.symm.injective maps

/-- `Q` is thin over a transitive relation `R` on its vertices: it is separated, its edges join
`R`-related vertices, and each function on vertices that takes edges to `R`-related pairs extends
to a map (which is then unique). -/
structure Thin
    (Q : SSet.{u}) where
  /-- The relation on vertices. -/
  R : Q _⦋0⦌ → Q _⦋0⦌ → Prop
  sep : Sep Q
  rel (edge : Q _⦋1⦌) :
    R (vtx edge 0) (vtx edge 1)
  trans {v₀ b v₂ : Q _⦋0⦌} :
    R v₀ b → R b v₂ → R v₀ v₂
  /-- The extension of a function on vertices to a map. -/
  lift {A : SSet.{u}}
    (val : A _⦋0⦌ → Q _⦋0⦌)
    (hval : ∀ edge : A _⦋1⦌,
      R (val (vtx edge 0)) (val (vtx edge 1))) :
    A ⟶ Q
  lift_app {A : SSet.{u}}
    (val : A _⦋0⦌ → Q _⦋0⦌)
    (hval : ∀ edge : A _⦋1⦌,
      R (val (vtx edge 0)) (val (vtx edge 1)))
    (v : A _⦋0⦌) :
    (lift val hval).app _ v = val v

theorem Thin.refl {Q : SSet.{u}}
    (th : Thin Q) (v : Q _⦋0⦌) :
    th.R v v := by
  simpa only [vtx_degEdge] using th.rel (degEdge v)

theorem Thin.rel_app {S Q : SSet.{u}}
    (th : Thin Q) (φ : S ⟶ Q)
    (edge : S _⦋1⦌) :
    th.R (φ.app _ (vtx edge 0))
      (φ.app _ (vtx edge 1)) := by
  have image := th.rel (φ.app _ edge)
  simpa only [vtx_app] using image

theorem nerve_vtx {L : Type u} [Preorder L]
    {n : ℕ} (s : (nerve L) _⦋n⦌)
    (i : Fin (n + 1)) :
    nerveEquiv (vtx s i) = s.obj i :=
  rfl

theorem nerve_ext {L : Type u} [Preorder L]
    {n : ℕ} {s t : (nerve L) _⦋n⦌}
    (objs : ∀ i, s.obj i = t.obj i) :
    s = t :=
  _root_.CategoryTheory.Functor.ext objs
    (fun _ _ _ =>
      Subsingleton.elim _ _)

/-- What a function on vertices, monotone along edges, does to `n`-simplices. -/
def nerveLiftApp {L : Type u} [Preorder L]
    {S : SSet.{u}} (val : S _⦋0⦌ → L)
    (hval : ∀ edge : S _⦋1⦌,
      val (vtx edge 0) ≤ val (vtx edge 1))
    (n : ℕ) (s : S _⦋n⦌) :
    (nerve L) _⦋n⦌ :=
  Monotone.functor
    (f := fun i : Fin (n + 1) => val (vtx s i))
    (fun i j hij => by
      have step :=
        hval (S.map (SimplexCategory.mkOfLe i j hij).op s)
      rw [vtx_map, vtx_map] at step
      exact step)

/-- The nerve of a preorder is thin, with the order as its relation. -/
def thinNerve (L : Type u)
    [Preorder L] : Thin (nerve L) where
  R v w :=
    nerveEquiv v ≤ nerveEquiv w
  sep S φ ψ same := by
    refine NatTrans.ext (funext fun m =>
      ConcreteCategory.hom_ext _ _ fun s => ?_)
    refine nerve_ext fun i => ?_
    rw [← nerve_vtx, ← nerve_vtx,
      ← vtx_app, ← vtx_app, same]
  rel edge :=
    leOfHom (edge.map (homOfLE (Fin.zero_le 1)))
  trans := le_trans
  lift {S} val hval :=
    { app m := ↾fun s =>
        nerveLiftApp (fun v => nerveEquiv (val v))
          hval m.unop.len s
      naturality := by
        rintro ⟨⟨p⟩⟩ ⟨⟨q⟩⟩ θ
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        exact nerve_ext fun i => by
          show nerveEquiv (val (vtx (S.map θ.unop.op s) i)) =
            nerveEquiv (val (vtx s _))
          rw [vtx_map]
          rfl }
  lift_app val hval v := by
    apply nerveEquiv.injective
    show nerveEquiv (val (vtx v 0)) = _
    rw [vtx_zero]

/-- The only vertex of `Δ[0]`. -/
abbrev pt :
    (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt
    (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    v = pt :=
  stdSimplex.obj₀Equiv.injective
    ((Fin.fin_one_eq_zero _).trans
      (Fin.fin_one_eq_zero _).symm)

theorem comp_app_apply {S T V : SSet.{u}}
    (φ : S ⟶ T) (ψ : T ⟶ V)
    {m : SimplexCategoryᵒᵖ} (s : S.obj m) :
    (φ ≫ ψ).app _ s =
      ψ.app _ (φ.app _ s) :=
  rfl

theorem const_app_zero {S T : SSet.{u}}
    (t : T _⦋0⦌) (s : S _⦋0⦌) :
    (const t : S ⟶ T).app _ s = t :=
  vtx_zero t 0

theorem yonedaEquiv_symm_app_zero
    {S : SSet.{u}} (s : S _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (yonedaEquiv.symm s).app _ v = s := by
  obtain rfl := eq_pt v
  rw [yonedaEquiv_symm_app_vtx, vtx_zero]

theorem yonedaEquiv_symm_comp'
    {S T : SSet.{u}} {n : ℕ}
    (s : S _⦋n⦌) (φ : S ⟶ T) :
    yonedaEquiv.symm s ≫ φ =
      yonedaEquiv.symm (φ.app _ s) := by
  refine SSet.yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `Δ[0]` is thin, all of its vertices being related. -/
def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ φ ψ _ :=
    stdSimplex.isTerminalObj₀.hom_ext φ ψ
  rel _ := trivial
  trans _ _ := trivial
  lift {S} _ _ :=
    stdSimplex.isTerminalObj₀.from S
  lift_app val _ v :=
    (eq_pt _).trans (eq_pt (val v)).symm

theorem pullback_cond_app {S T B : SSet.{u}}
    (p : S ⟶ B) (q : T ⟶ B)
    {m : SimplexCategoryᵒᵖ}
    (s : (pullback p q).obj m) :
    p.app _ ((pullback.fst p q).app _ s) =
      q.app _ ((pullback.snd p q).app _ s) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app
      (pullback.condition (f := p) (g := q)) m) s

theorem pullback_ext' {S T B : SSet.{u}}
    {f : S ⟶ B} {g : T ⟶ B}
    {n : ℕ} {s t : (pullback f g) _⦋n⦌}
    (left : (pullback.fst f g).app _ s =
      (pullback.fst f g).app _ t)
    (right : (pullback.snd f g).app _ s =
      (pullback.snd f g).app _ t) :
    s = t := by
  have maps :
      SSet.yonedaEquiv.symm s =
        SSet.yonedaEquiv.symm t := by
    refine pullback.hom_ext ?_ ?_
    · rw [yonedaEquiv_symm_comp',
        yonedaEquiv_symm_comp', left]
    · rw [yonedaEquiv_symm_comp',
        yonedaEquiv_symm_comp', right]
  exact SSet.yonedaEquiv.symm.injective maps

/-- Two vertices with a common image give a vertex of `pullback f g`. -/
def pullbackVertex {S T B : SSet.{u}}
    {f : S ⟶ B} {g : T ⟶ B}
    (s : S _⦋0⦌) (t : T _⦋0⦌)
    (e : f.app _ s = g.app _ t) :
    (pullback f g) _⦋0⦌ :=
  yonedaEquiv
    (pullback.lift
      (yonedaEquiv.symm s)
      (yonedaEquiv.symm t)
      (by
        rw [yonedaEquiv_symm_comp',
          yonedaEquiv_symm_comp', e]))

theorem pullbackVertex_fst {S T B : SSet.{u}}
    {f : S ⟶ B} {g : T ⟶ B}
    (s : S _⦋0⦌) (t : T _⦋0⦌)
    (e : f.app _ s = g.app _ t) :
    (pullback.fst f g).app _
        (pullbackVertex s t e) = s := by
  rw [pullbackVertex,
    ← yonedaEquiv_comp, pullback.lift_fst,
    Equiv.apply_symm_apply]

theorem pullbackVertex_snd {S T B : SSet.{u}}
    {f : S ⟶ B} {g : T ⟶ B}
    (s : S _⦋0⦌) (t : T _⦋0⦌)
    (e : f.app _ s = g.app _ t) :
    (pullback.snd f g).app _
        (pullbackVertex s t e) = t := by
  rw [pullbackVertex,
    ← yonedaEquiv_comp, pullback.lift_snd,
    Equiv.apply_symm_apply]

/-- A pullback of thin simplicial sets over a separated base is thin, for the componentwise
relation. -/
def thinPullback {S T B : SSet.{u}}
    (p : S ⟶ B) (q : T ⟶ B)
    (thS : Thin S) (thT : Thin T)
    (sepB : Sep B) :
    Thin (pullback p q) where
  R v w :=
    thS.R ((pullback.fst p q).app _ v)
        ((pullback.fst p q).app _ w) ∧
      thT.R ((pullback.snd p q).app _ v)
        ((pullback.snd p q).app _ w)
  sep _ φ ψ same :=
    pullback.hom_ext
      (thS.sep _ _ fun v => by
        simp only [comp_app_apply, same])
      (thT.sep _ _ fun v => by
        simp only [comp_app_apply, same])
  rel edge :=
    ⟨thS.rel_app (pullback.fst p q) edge,
      thT.rel_app (pullback.snd p q) edge⟩
  trans r r' :=
    ⟨thS.trans r.1 r'.1, thT.trans r.2 r'.2⟩
  lift val hval :=
    pullback.lift
      (thS.lift
        (fun v => (pullback.fst p q).app _ (val v))
        fun edge => (hval edge).1)
      (thT.lift
        (fun v => (pullback.snd p q).app _ (val v))
        fun edge => (hval edge).2)
      (sepB _ _ fun v => by
        simp only [comp_app_apply, thS.lift_app,
          thT.lift_app, pullback_cond_app])
  lift_app val hval v :=
    pullback_ext'
      (by
        rw [← comp_app_apply,
          pullback.lift_fst, thS.lift_app])
      (by
        rw [← comp_app_apply,
          pullback.lift_snd, thT.lift_app])

theorem sep_tensor {S T : SSet.{u}}
    (sepS : Sep S) (sepT : Sep T) :
    Sep (S ⊗ T) := by
  intro V φ ψ same
  exact CartesianMonoidalCategory.hom_ext _ _
    (sepS _ _ fun v => by
      simp only [comp_app_apply, same])
    (sepT _ _ fun v => by
      simp only [comp_app_apply, same])

/-- The simplex of `K ⊗ A` whose two components are `s` and `t`. -/
abbrev pair {K A : SSet.{u}}
    {n : ℕ} (s : K _⦋n⦌) (t : A _⦋n⦌) :
    (K ⊗ A) _⦋n⦌ :=
  (s, t)

theorem vtx_pair {K A : SSet.{u}} {n : ℕ}
    (s : K _⦋n⦌) (t : A _⦋n⦌)
    (i : Fin (n + 1)) :
    vtx (pair s t) i =
      pair (vtx s i) (vtx t i) :=
  rfl

theorem whiskerLeft_app_pair
    {K A B : SSet.{u}} (φ : A ⟶ B)
    {n : ℕ} (s : K _⦋n⦌) (t : A _⦋n⦌) :
    (K ◁ φ).app _ (pair s t) =
      pair s (φ.app _ t) :=
  rfl

/-- Data making `Y` an exponential `Q^K`: a natural correspondence between maps into `Y` and
maps `K ⊗ - ⟶ Q`. -/
structure ExpData
    (Y K Q : SSet.{u}) where
  /-- Transposition of maps. -/
  Φ {A : SSet.{u}} :
    (A ⟶ Y) ≃ (K ⊗ A ⟶ Q)
  nat {A B : SSet.{u}}
    (θ : A ⟶ B) (ψ : B ⟶ Y) :
    Φ (θ ≫ ψ) = K ◁ θ ≫ Φ ψ

namespace ExpData

variable {W L Z : SSet.{u}}
variable (D : ExpData W L Z)

/-- The value at a vertex of `K` of a vertex of the exponential `Q^K`. -/
def ev (l : L _⦋0⦌)
    (w : W _⦋0⦌) : Z _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm w)).app _
    (pair l pt)

theorem Φ_app {B : SSet.{u}}
    (φ : B ⟶ W)
    (l : L _⦋0⦌) (b : B _⦋0⦌) :
    (D.Φ φ).app _ (pair l b) =
      D.ev l (φ.app _ b) := by
  have transposed := D.nat (yonedaEquiv.symm b) φ
  rw [yonedaEquiv_symm_comp' b φ] at transposed
  rw [ev, transposed, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem ext₀ (sepZ : Sep Z)
    {w w' : W _⦋0⦌}
    (same : ∀ l, D.ev l w = D.ev l w') :
    w = w' := by
  have maps :
      D.Φ (yonedaEquiv.symm w) =
        D.Φ (yonedaEquiv.symm w') := by
    refine sepZ _ _ fun v => ?_
    rw [show v = pair v.1 v.2 from rfl,
      D.Φ_app, D.Φ_app,
      yonedaEquiv_symm_app_zero,
      yonedaEquiv_symm_app_zero, same]
  exact SSet.yonedaEquiv.symm.injective
    (D.Φ.injective maps)

theorem rel_ev (th : Thin Z)
    (w : W _⦋0⦌) (edge : L _⦋1⦌) :
    th.R (D.ev (vtx edge 0) w)
      (D.ev (vtx edge 1) w) := by
  have along := th.rel_app
    (D.Φ (yonedaEquiv.symm w))
    (pair edge (degEdge pt))
  rw [vtx_pair, vtx_pair,
    D.Φ_app, D.Φ_app,
    yonedaEquiv_symm_app_zero,
    yonedaEquiv_symm_app_zero] at along
  exact along

/-- If `Q` is thin, then so is any exponential `Q^K`; its relation is that of `Q`, tested at each
vertex of `K`. -/
def thin (th : Thin Z) :
    Thin W where
  R v w :=
    ∀ l, th.R (D.ev l v) (D.ev l w)
  sep _ φ ψ same :=
    D.Φ.injective
      (th.sep _ _ fun v => by
        rw [show v = pair v.1 v.2 from rfl,
          D.Φ_app, D.Φ_app, same])
  rel edge l := by
    have along := th.rel_app
      (D.Φ (𝟙 W)) (pair (degEdge l) edge)
    rw [vtx_pair, vtx_pair,
      vtx_degEdge, vtx_degEdge,
      D.Φ_app, D.Φ_app] at along
    exact along
  trans r r' l :=
    th.trans (r l) (r' l)
  lift {B} val hval :=
    D.Φ.symm
      (th.lift
        (fun v : (L ⊗ B) _⦋0⦌ =>
          D.ev v.1 (val v.2))
        fun s =>
          th.trans (hval s.2 (vtx s.1 0))
            (D.rel_ev th (val (vtx s.2 1)) s.1))
  lift_app val hval b :=
    D.ext₀ th.sep fun l => by
      rw [← D.Φ_app,
        Equiv.apply_symm_apply, th.lift_app]

/-- A map `K ⟶ Q`, regarded as a vertex of `Q^K`. -/
def vert (φ : L ⟶ Z) :
    W _⦋0⦌ :=
  yonedaEquiv
    (D.Φ.symm (fst L Δ[0] ≫ φ))

theorem ev_vert (φ : L ⟶ Z)
    (l : L _⦋0⦌) :
    D.ev l (D.vert φ) =
      φ.app _ l := by
  have transposed :
      D.Φ (yonedaEquiv.symm (D.vert φ)) =
        fst L Δ[0] ≫ φ := by
    rw [vert,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [ev, transposed]
  rfl

end ExpData

/-- The internal hom `ihom K Q` represents maps out of `K ⊗ -`. -/
def expIhom (L Z : SSet.{u}) :
    ExpData ((ihom L).obj Z) L Z where
  Φ := ⟨uncurry, curry,
    curry_uncurry, uncurry_curry⟩
  nat θ ψ :=
    uncurry_natural_left θ ψ

/-- The simplicial hom `sHom K Q` represents maps out of `K ⊗ -`. -/
def expSHom (L Z : SSet.{u}) :
    ExpData (sHom L Z) L Z where
  Φ {A} :=
    (Functor.functorHomEquiv L Z A).trans
      (Functor.homObjEquiv L Z A)
  nat _ _ := rfl

theorem expIhom_ev {L Z : SSet.{u}}
    (l : L _⦋0⦌)
    (w : ((ihom L).obj Z) _⦋0⦌) :
    (expIhom L Z).ev l w =
      ((ihom.ev L).app Z).app _
        (pair l w) := by
  show (uncurry (yonedaEquiv.symm w)).app _ (pair l pt) = _
  rw [uncurry_eq, comp_app_apply,
    whiskerLeft_app_pair,
    yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {L Z : SSet.{u}}
    (l : L _⦋0⦌)
    (w : ((ihom L).obj Z) _⦋0⦌) :
    (lift (const l) (𝟙 _) ≫
        (ihom.ev L).app Z).app _ w =
      (expIhom L Z).ev l w := by
  refine Eq.trans ?_ (expIhom_ev l w).symm
  show ((ihom.ev L).app Z).app _
    (pair ((const l).app _ w) w) = _
  rw [const_app_zero]

/-- When `R x y` holds in a thin simplicial set, the corresponding edge from `x` to `y`. -/
def edgeMap {Z : SSet.{u}}
    (th : Thin Z) {v w : Z _⦋0⦌}
    (r : th.R v w) :
    Δ[1] ⟶ Z :=
  th.lift
    (fun a =>
      if stdSimplex.obj₀Equiv a = 0 then v else w)
    fun s => by
      have mono :
          stdSimplex.obj₀Equiv (vtx s 0) ≤
            stdSimplex.obj₀Equiv (vtx s 1) :=
        stdSimplex.monotone_apply s (Fin.zero_le 1)
      generalize stdSimplex.obj₀Equiv (vtx s 0) = a at *
      generalize stdSimplex.obj₀Equiv (vtx s 1) = b at *
      fin_cases a <;> fin_cases b <;>
        simp_all [th.refl]

theorem edgeMap_zero {Z : SSet.{u}}
    (th : Thin Z) {v w : Z _⦋0⦌}
    (r : th.R v w) :
    (edgeMap th r).app _
        (stdSimplex.obj₀Equiv.symm 0) = v := by
  rw [edgeMap, th.lift_app]
  exact if_pos (Equiv.apply_symm_apply _ _)

theorem edgeMap_one {Z : SSet.{u}}
    (th : Thin Z) {v w : Z _⦋0⦌}
    (r : th.R v w) :
    (edgeMap th r).app _
        (stdSimplex.obj₀Equiv.symm 1) = w := by
  rw [edgeMap, th.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- A vertex of a thin simplicial set which is related to every vertex is initial. -/
theorem isHomInitial_of_thin {Z : SSet.{u}}
    (th : Thin Z) (a : Z _⦋0⦌)
    (least : ∀ v, th.R a v) :
    IsHomInitial Z a := by
  intro b
  let D := expIhom Δ[1] Z
  let bdry : (ihom Δ[1]).obj Z ⟶ Z ⊗ Z :=
    lift
      (lift (const (stdSimplex.obj₀Equiv.symm 0))
          (𝟙 _) ≫
        (ihom.ev Δ[1]).app Z)
      (lift (const (stdSimplex.obj₀Equiv.symm 1))
          (𝟙 _) ≫
        (ihom.ev Δ[1]).app Z)
  let corner : Δ[0] ⟶ Z ⊗ Z :=
    lift (const a) (const b)
  change trivialFibrations (toUnit (pullback bdry corner))
  have bdry_app (γ : ((ihom Δ[1]).obj Z) _⦋0⦌) :
      bdry.app _ γ =
        pair
          (D.ev (stdSimplex.obj₀Equiv.symm 0) γ)
          (D.ev (stdSimplex.obj₀Equiv.symm 1) γ) :=
    Prod.ext
      (lift_const_ev_app _ γ)
      (lift_const_ev_app _ γ)
  have corner_app (t : (Δ[0] : SSet.{u}) _⦋0⦌) :
      corner.app _ t = pair a b :=
    Prod.ext
      (@const_app_zero Δ[0] Z a t)
      (@const_app_zero Δ[0] Z b t)
  -- a vertex of the mapping space is an edge with the prescribed ends
  have ends_eq (p : (pullback bdry corner) _⦋0⦌) :
      pair
        (D.ev (stdSimplex.obj₀Equiv.symm 0)
          ((pullback.fst bdry corner).app _ p))
        (D.ev (stdSimplex.obj₀Equiv.symm 1)
          ((pullback.fst bdry corner).app _ p)) =
        pair a b := by
    have cond := pullback_cond_app bdry corner p
    rw [bdry_app, corner_app] at cond
    exact cond
  have start (p : (pullback bdry corner) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0)
        ((pullback.fst bdry corner).app _ p) = a :=
    congrArg Prod.fst (ends_eq p)
  have stop (p : (pullback bdry corner) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 1)
        ((pullback.fst bdry corner).app _ p) = b :=
    congrArg Prod.snd (ends_eq p)
  -- hence there is at most one
  have only (p p' : (pullback bdry corner) _⦋0⦌) :
      p = p' := by
    refine pullback_ext'
      (D.ext₀ th.sep fun l => ?_)
      ((eq_pt _).trans (eq_pt _).symm)
    obtain ⟨j, rfl⟩ :=
      stdSimplex.obj₀Equiv.symm.surjective l
    fin_cases j
    · exact (start p).trans (start p').symm
    · exact (stop p).trans (stop p').symm
  -- and the relation between `a` and `b` supplies one
  have at₀ :
      D.ev (stdSimplex.obj₀Equiv.symm 0)
        (D.vert (edgeMap th (least b))) = a :=
    (D.ev_vert _ _).trans (edgeMap_zero th (least b))
  have at₁ :
      D.ev (stdSimplex.obj₀Equiv.symm 1)
        (D.vert (edgeMap th (least b))) = b :=
    (D.ev_vert _ _).trans (edgeMap_one th (least b))
  let p₀ : (pullback bdry corner) _⦋0⦌ :=
    pullbackVertex
      (D.vert (edgeMap th (least b))) pt
      (by rw [bdry_app, corner_app, at₀, at₁])
  -- a thin simplicial set with a single vertex is terminal
  have thinMap : Thin (pullback bdry corner) :=
    thinPullback _ _ (D.thin th) thinPoint
      (sep_tensor th.sep th.sep)
  have final : IsTerminal (pullback bdry corner) :=
    IsTerminal.ofUniqueHom
      (fun B =>
        thinMap.lift (fun _ => p₀)
          fun _ => thinMap.refl _)
      fun B m =>
        thinMap.sep _ _ fun _ => only _ _
  have iso : IsIso (toUnit (pullback bdry corner)) :=
    ⟨⟨final.from _, final.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext
        _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app
    {W L Z B : SSet.{u}}
    (D : ExpData W L Z)
    (φ : L ⊗ B ⟶ Z)
    (l : L _⦋0⦌) (b : B _⦋0⦌) :
    D.ev l ((D.Φ.symm φ).app _ b) =
      φ.app _ (pair l b) := by
  have value := D.Φ_app (D.Φ.symm φ) l b
  rw [Equiv.apply_symm_apply] at value
  exact value.symm

theorem expIhom_ev_map
    {L Z Z' : SSet.{u}}
    (φ : Z ⟶ Z') (l : L _⦋0⦌)
    (w : ((ihom L).obj Z) _⦋0⦌) :
    (expIhom L Z').ev l
        (((ihom L).map φ).app _ w) =
      φ.app _ ((expIhom L Z).ev l w) := by
  rw [expIhom_ev, expIhom_ev]
  have square :=
    NatTrans.congr_app (ihom.ev_naturality L φ) (op ⦋0⦌)
  exact ConcreteCategory.congr_hom square
    (pair (A := (ihom L).obj Z) l w)

theorem evS_evVertex (S : SSet.{u})
    (j : Fin 2)
    (γ : (sHom Δ[1] S) _⦋0⦌) :
    (expSHom Δ[0] S).ev pt
        ((S.evVertex j).app _ γ) =
      (expSHom Δ[1] S).ev
        (stdSimplex.obj₀Equiv.symm j) γ := by
  have moved :
      (expSHom Δ[0] S).ev pt
          ((S.evVertex j).app _ γ) =
        (expSHom Δ[1] S).ev
          ((const (stdSimplex.obj₀Equiv.symm j) :
            Δ[0] ⟶ Δ[1]).app _ pt) γ :=
    rfl
  rw [moved, const_app_zero]

theorem evS_toE (S : SSet.{u})
    (s : S _⦋0⦌) :
    (expSHom Δ[0] S).ev pt
        (S.toEHomStdSimplexZero.app _ s) = s := by
  obtain ⟨θ, hθ⟩ : ∃ θ : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] S).ev pt
          (S.toEHomStdSimplexZero.app _ s) =
        S.map θ s :=
    ⟨_, rfl⟩
  have trivialθ : θ = 𝟙 _ :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hθ, trivialθ, Functor.map_id_apply]

theorem vtx_yonedaEquiv {S : SSet.{u}}
    {m : ℕ} (φ : Δ[m] ⟶ S)
    (j : Fin (m + 1)) :
    vtx (yonedaEquiv φ) j =
      φ.app _ (stdSimplex.obj₀Equiv.symm j) := by
  have value :=
    yonedaEquiv_symm_app_vtx (yonedaEquiv φ) j
  rw [Equiv.symm_apply_apply] at value
  exact value.symm

/-- The face `δ 1` of an edge is its starting vertex. -/
theorem δ_one_eq_vtx {S : SSet.{u}}
    (edge : S _⦋1⦌) :
    S.δ 1 edge = vtx edge 0 := by
  show S.map (SimplexCategory.δ 1).op edge = _
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- The face `δ 0` of an edge is its end vertex. -/
theorem δ_zero_eq_vtx {S : SSet.{u}}
    (edge : S _⦋1⦌) :
    S.δ 0 edge = vtx edge 1 := by
  show S.map (SimplexCategory.δ 0).op edge = _
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

theorem Thin.rel_map {S T : SSet.{u}}
    (thS : Thin S) (thT : Thin T)
    (φ : S ⟶ T) {v w : S _⦋0⦌}
    (r : thS.R v w) :
    thT.R (φ.app _ v)
      (φ.app _ w) := by
  have image :=
    thT.rel_app φ (yonedaEquiv (edgeMap thS r))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv,
    edgeMap_zero, edgeMap_one] at image
  exact image

/-- A vertex of a thin simplicial set to which every vertex is related is final. -/
theorem isHomTerminal_of_thin {Z : SSet.{u}}
    (th : Thin Z) (b : Z _⦋0⦌)
    (greatest : ∀ v, th.R v b) :
    IsHomTerminal Z b := by
  intro a
  let D := expIhom Δ[1] Z
  let bdry : (ihom Δ[1]).obj Z ⟶ Z ⊗ Z :=
    lift
      (lift (const (stdSimplex.obj₀Equiv.symm 0))
          (𝟙 _) ≫
        (ihom.ev Δ[1]).app Z)
      (lift (const (stdSimplex.obj₀Equiv.symm 1))
          (𝟙 _) ≫
        (ihom.ev Δ[1]).app Z)
  let corner : Δ[0] ⟶ Z ⊗ Z :=
    lift (const a) (const b)
  change trivialFibrations (toUnit (pullback bdry corner))
  have bdry_app (γ : ((ihom Δ[1]).obj Z) _⦋0⦌) :
      bdry.app _ γ =
        pair
          (D.ev (stdSimplex.obj₀Equiv.symm 0) γ)
          (D.ev (stdSimplex.obj₀Equiv.symm 1) γ) :=
    Prod.ext
      (lift_const_ev_app _ γ)
      (lift_const_ev_app _ γ)
  have corner_app (t : (Δ[0] : SSet.{u}) _⦋0⦌) :
      corner.app _ t = pair a b :=
    Prod.ext
      (@const_app_zero Δ[0] Z a t)
      (@const_app_zero Δ[0] Z b t)
  -- the ends of an edge in the mapping space are `a` and `b`
  have ends_eq (p : (pullback bdry corner) _⦋0⦌) :
      pair
        (D.ev (stdSimplex.obj₀Equiv.symm 0)
          ((pullback.fst bdry corner).app _ p))
        (D.ev (stdSimplex.obj₀Equiv.symm 1)
          ((pullback.fst bdry corner).app _ p)) =
        pair a b := by
    have cond := pullback_cond_app bdry corner p
    rw [bdry_app, corner_app] at cond
    exact cond
  have start (p : (pullback bdry corner) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0)
        ((pullback.fst bdry corner).app _ p) = a :=
    congrArg Prod.fst (ends_eq p)
  have stop (p : (pullback bdry corner) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 1)
        ((pullback.fst bdry corner).app _ p) = b :=
    congrArg Prod.snd (ends_eq p)
  -- which determines the edge
  have only (p p' : (pullback bdry corner) _⦋0⦌) :
      p = p' := by
    refine pullback_ext'
      (D.ext₀ th.sep fun l => ?_)
      ((eq_pt _).trans (eq_pt _).symm)
    obtain ⟨j, rfl⟩ :=
      stdSimplex.obj₀Equiv.symm.surjective l
    fin_cases j
    · exact (start p).trans (start p').symm
    · exact (stop p).trans (stop p').symm
  -- such an edge exists because `a` is related to `b`
  have at₀ :
      D.ev (stdSimplex.obj₀Equiv.symm 0)
        (D.vert (edgeMap th (greatest a))) = a :=
    (D.ev_vert _ _).trans (edgeMap_zero th (greatest a))
  have at₁ :
      D.ev (stdSimplex.obj₀Equiv.symm 1)
        (D.vert (edgeMap th (greatest a))) = b :=
    (D.ev_vert _ _).trans (edgeMap_one th (greatest a))
  let p₀ : (pullback bdry corner) _⦋0⦌ :=
    pullbackVertex
      (D.vert (edgeMap th (greatest a))) pt
      (by rw [bdry_app, corner_app, at₀, at₁])
  -- thinness then makes the mapping space terminal
  have thinMap : Thin (pullback bdry corner) :=
    thinPullback _ _ (D.thin th) thinPoint
      (sep_tensor th.sep th.sep)
  have final : IsTerminal (pullback bdry corner) :=
    IsTerminal.ofUniqueHom
      (fun B =>
        thinMap.lift (fun _ => p₀)
          fun _ => thinMap.refl _)
      fun B m =>
        thinMap.sep _ _ fun _ => only _ _
  have iso : IsIso (toUnit (pullback bdry corner)) :=
    ⟨⟨final.from _, final.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext
        _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

end ThinTools

namespace Model

open NerveTools ThinTools

/-- The objects of `Bool^{×,Fin∗}`: a pointed set `⟨n⟩` with truth values `(c₁, …, cₙ)`. -/
structure Obj where
  /-- The number of non-base points. -/
  n : ℕ
  /-- The truth value attached to each non-base point. -/
  c : Fin n → Bool

/-- The image of a non-base point under a based map; `none` is the base point. -/
abbrev ap {k l : ℕ}
    (φ : FinPointed.of k ⟶ FinPointed.of l)
    (i : Fin k) : Option (Fin l) :=
  φ.hom.toFun (some i)

theorem ap_comp {k l r : ℕ}
    (φ : FinPointed.of k ⟶ FinPointed.of l)
    (ψ : FinPointed.of l ⟶ FinPointed.of r)
    (i : Fin k) :
    ap (φ ≫ ψ) i =
      ψ.hom.toFun (ap φ i) :=
  rfl

theorem ap_none {k l : ℕ}
    (φ : FinPointed.of k ⟶ FinPointed.of l) :
    φ.hom.toFun none = none :=
  φ.hom.map_point

/-- The condition for `α` to define a morphism `x ⟶ y`: for each `j`, the conjunction
`⋀_{α(i) = j} xᵢ` implies `y_j`. -/
def Good (a b : Obj)
    (φ : FinPointed.of a.n ⟶ FinPointed.of b.n) :
    Prop :=
  ∀ j,
    (∀ i, ap φ i = some j → a.c i = true) →
      b.c j = true

instance : Category Obj where
  Hom a b :=
    {φ : FinPointed.of a.n ⟶ FinPointed.of b.n //
      Good a b φ}
  id a := ⟨𝟙 _, fun j hj => hj j rfl⟩
  comp φ ψ :=
    ⟨φ.1 ≫ ψ.1, fun k hk =>
      ψ.2 k fun j hj =>
        φ.2 j fun i hi =>
          hk i (by
            rw [ap_comp, hi]
            exact hj)⟩
  id_comp φ :=
    Subtype.ext (Category.id_comp φ.1)
  comp_id φ :=
    Subtype.ext (Category.comp_id φ.1)
  assoc φ ψ χ :=
    Subtype.ext (Category.assoc φ.1 ψ.1 χ.1)

/-- The functor `q : Bool^{×,Fin∗} ⥤ Fin∗` forgetting the truth values. -/
def P : Obj ⥤ FinPointed where
  obj a := FinPointed.of a.n
  map φ := φ.1

/-- The functor `π` taking a tuple `(cᵢ)` to its product `⋀ cᵢ` in `Bool`. -/
def Pr : Obj ⥤ Bool where
  obj a :=
    decide (∀ i, a.c i = true)
  map {a b} φ := homOfLE (by
    rw [Bool.le_iff_imp]
    intro all
    simp only [decide_eq_true_eq] at all ⊢
    exact fun j => φ.2 j fun i _ => all i)

/-- The pushforward `α_! x` of `x` along `α`, with entries `(α_! x)_j = ⋀_{α(i) = j} xᵢ`. -/
def pushObj (a : Obj) {k : ℕ}
    (φ : FinPointed.of a.n ⟶ FinPointed.of k) :
    Obj :=
  ⟨k, fun j =>
    decide (∀ i, ap φ i = some j → a.c i = true)⟩

/-- The lift `x ⟶ α_! x` of `α`, which is coCartesian. -/
def pushHom (a : Obj) {k : ℕ}
    (φ : FinPointed.of a.n ⟶ FinPointed.of k) :
    a ⟶ pushObj a φ :=
  ⟨φ, fun _ all => decide_eq_true all⟩

theorem isStrongCocart_pushHom (a : Obj)
    {k : ℕ}
    (φ : FinPointed.of a.n ⟶ FinPointed.of k) :
    IsStrongCocart P
      (pushHom a φ) := by
  intro b ψ θ hθ
  refine ⟨⟨θ, fun l hl => ψ.2 l fun i hit => ?_⟩,
    ⟨Subtype.ext hθ, rfl⟩,
    fun _ hm => Subtype.ext hm.2⟩
  have through :
      (P.map ψ).hom.toFun (some i) =
        θ.hom.toFun (ap φ i) := by
    rw [← hθ]
    rfl
  change (P.map ψ).hom.toFun (some i) = some l at hit
  rw [through] at hit
  cases hφ : ap φ i with
  | some j =>
    rw [hφ] at hit
    exact of_decide_eq_true (hl j hit) i hφ
  | none =>
    -- `θ` fixes the base point, so `l` is not hit
    rw [hφ] at hit
    have clash : (none : Option (Fin b.n)) = some l :=
      θ.hom.map_point.symm.trans hit
    exact absurd clash (by simp)

/-- The nerve of `Bool^{×,Fin∗}`, the total space of the fibration. -/
abbrev total : SSet.{0} :=
  nerve Obj

/-- The map `Bool^{×,Fin∗} ⟶ N(Fin∗)` induced by `q`. -/
abbrev proj :
    total ⟶ finPointedNerve.{0} :=
  nerveMap P ≫
    up (nerve FinPointed)

/-- The functor `π : Bool^{×,Fin∗} ⟶ N(Bool)`, taking a tuple to its conjunction. -/
abbrev product :
    total ⟶ nerve Bool :=
  nerveMap Pr

/-- Regard a chain of composable arrows of `Fin∗` as a simplex of the lifted nerve `N(Fin∗)`. -/
def fpSimplex {m : ℕ}
    (c : ComposableArrows FinPointed m) :
    finPointedNerve.{0} _⦋m⦌ :=
  ULift.up c

/-- A morphism of `Obj`, seen as an edge of the total space. -/
abbrev edge {a b : Obj}
    (φ : a ⟶ b) : total _⦋1⦌ :=
  ComposableArrows.mk₁ φ

theorem proj_edge {a b : Obj}
    (φ : a ⟶ b) :
    proj.app _ (edge φ) =
      ULift.up (ComposableArrows.mk₁ (P.map φ)) := by
  refine congrArg ULift.up
    (ComposableArrows.ext₁ rfl rfl ?_)
  simp
  rfl

theorem pr_push_le {a b : Obj}
    (φ : a ⟶ b) :
    Pr.obj (pushObj a (P.map φ)) ≤
      Pr.obj b := by
  obtain ⟨fac, _⟩ :=
    isStrongCocart_pushHom a (P.map φ) φ (𝟙 _)
      (Category.comp_id _)
  exact leOfHom (Pr.map fac)

theorem horn_edge_eq :
    horn.edge.{0} 2 0 0 1
        (Fin.zero_le _) (by decide) =
      (horn₂₀.ι₀₁).app _
        (yonedaEquiv (𝟙 Δ[1])) := by
  refine Subtype.ext ?_
  decide

/-- If `h` is a coCartesian edge, its target has the same conjunction as the transport of its
source along `q(h)`. -/
theorem pr_target {a b : Obj}
    (φ : a ⟶ b)
    (hφ : IsCocartesianEdge proj (edge φ)) :
    Pr.obj b =
      Pr.obj (pushObj a (P.map φ)) := by
  refine (le_antisymm (pr_push_le φ) ?_).symm
  let ψ := pushHom a (P.map φ)
  -- the horn with edges `φ` and `ψ` out of `a`
  have agree :
      stdSimplex.δ 1 ≫ yonedaEquiv.symm (edge φ) =
        stdSimplex.δ 1 ≫ yonedaEquiv.symm (edge ψ) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm,
      stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _
      (ComposableArrows.ext₀ rfl)
  let σ : (Λ[2, 0] : SSet.{0}) ⟶ total :=
    horn₂₀.isPushout.desc _ _ agree
  -- the triangle below it, whose last edge is an identity
  let base : Δ[2] ⟶ finPointedNerve.{0} :=
    yonedaEquiv.symm
      (ULift.up (ComposableArrows.mk₂
        (P.map φ) (𝟙 (P.obj b))))
  have faces : ∀ i, stdSimplex.δ i ≫ base =
      SSet.yonedaEquiv.symm
        ((finPointedNerve.{0}).δ i
          (ULift.up (ComposableArrows.mk₂
            (P.map φ) (𝟙 (P.obj b))))) :=
    fun _ =>
      stdSimplex.δ_comp_yonedaEquiv_symm ..
  have sq :
      CommSq σ Λ[2, 0].ι proj base := by
    refine ⟨?_⟩
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · rw [horn₂₀.isPushout.inl_desc_assoc,
        horn.ι_ι_assoc, faces,
        yonedaEquiv_symm_comp', proj_edge]
      exact congrArg
        (fun t : ComposableArrows FinPointed 1 =>
          SSet.yonedaEquiv.symm (fpSimplex t))
        (nerve.δ₂_mk₂_eq _ _).symm
    · rw [horn₂₀.isPushout.inr_desc_assoc,
        horn.ι_ι_assoc, faces,
        yonedaEquiv_symm_comp', proj_edge]
      refine congrArg
        (fun t : ComposableArrows FinPointed 1 =>
          SSet.yonedaEquiv.symm (fpSimplex t))
        ((nerve.δ₁_mk₂_eq _ _).trans
          ?_).symm
      rw [Category.comp_id]
      rfl
  have start :
      σ.app _ (horn.edge 2 0 0 1
        (Fin.zero_le _) (by decide)) = edge φ := by
    rw [horn_edge_eq,
      ← comp_app_apply horn₂₀.ι₀₁ σ,
      horn₂₀.isPushout.inl_desc, yonedaEquiv_symm_app_id]
  obtain ⟨⟨d⟩⟩ := hφ 0 σ base start sq
  let chain : ComposableArrows Obj 2 :=
    SSet.yonedaEquiv d.l
  have hchain : d.l = SSet.yonedaEquiv.symm chain :=
    (Equiv.symm_apply_apply _ _).symm
  have face₂ : stdSimplex.δ 2 ≫ d.l =
      SSet.yonedaEquiv.symm (edge φ) := by
    rw [← horn.ι_ι 0 2 (by decide),
      Category.assoc, d.fac_left]
    exact horn₂₀.isPushout.inl_desc _ _ agree
  have face₁ : stdSimplex.δ 1 ≫ d.l =
      SSet.yonedaEquiv.symm (edge ψ) := by
    rw [← horn.ι_ι 0 1 (by decide),
      Category.assoc, d.fac_left]
    exact horn₂₀.isPushout.inr_desc _ _ agree
  rw [hchain, stdSimplex.δ_comp_yonedaEquiv_symm]
    at face₂ face₁
  have end₂ :=
    congrArg (fun t : ComposableArrows Obj 1 => Pr.obj (t.obj 1))
      (SSet.yonedaEquiv.symm.injective face₂)
  have end₁ :=
    congrArg (fun t : ComposableArrows Obj 1 => Pr.obj (t.obj 1))
      (SSet.yonedaEquiv.symm.injective face₁)
  have middle : Pr.obj b = Pr.obj (chain.obj 1) :=
    end₂.symm
  have last : Pr.obj (chain.obj 2) =
      Pr.obj (pushObj a (P.map φ)) :=
    end₁
  calc
    Pr.obj b = Pr.obj (chain.obj 1) := middle
    _ ≤ Pr.obj (chain.obj 2) :=
      leOfHom (Pr.map (chain.map' 1 2))
    _ = Pr.obj (pushObj a (P.map φ)) := last

theorem cocartesianLift (v : total _⦋0⦌)
    (β : finPointedNerve.{0} _⦋1⦌)
    (hv : (finPointedNerve.{0} : SSet.{0}).δ 1 β =
      proj.app _ v) :
    ∃ γ : total _⦋1⦌,
      total.δ 1 γ = v ∧
        proj.app _ γ = β ∧
          IsCocartesianEdge proj γ := by
  rcases ComposableArrows.mk₀_surjective v with ⟨a, rfl⟩
  obtain ⟨β⟩ := β
  obtain ⟨s, t, α, rfl⟩ :=
    ComposableArrows.mk₁_surjective β
  have source : s = P.obj a :=
    congrArg
      (fun w : finPointedNerve.{0} _⦋0⦌ => w.down.obj 0) hv
  subst source
  refine ⟨edge (pushHom a (k := t) α),
    ComposableArrows.ext₀ rfl, proj_edge _, ?_⟩
  exact isCocartesianEdge_comp_up
    _ _ (isCocartesianEdge_nerveMap _ _
      (isStrongCocart_pushHom a α))

theorem isCategoricalEquivalence_of_isIso
    {S T : SSet.{0}}
    (φ : S ⟶ T) [IsIso φ] :
    IsCategoricalEquivalence φ := by
  intro A
  let whisker : _ ≅ _ :=
    ⟨eHomWhiskerLeft SSet A φ,
      eHomWhiskerLeft SSet A (inv φ),
      by
        rw [← eHomWhiskerLeft_comp,
          IsIso.hom_inv_id, eHomWhiskerLeft_id],
      by
        rw [← eHomWhiskerLeft_comp,
          IsIso.inv_hom_id, eHomWhiskerLeft_id]⟩
  exact (Cat.equivOfIso
    (hoFunctor.mapIso whisker)).isEquivalence_functor

theorem pi_vertex_ext {ι : Type}
    {F : ι → SSet.{0}}
    {a b : (∏ᶜ F) _⦋0⦌}
    (coord : ∀ j,
      (Pi.π F j).app _ a = (Pi.π F j).app _ b) :
    a = b := by
  refine SSet.yonedaEquiv.symm.injective
    (Pi.hom_ext _ _ fun j => ?_)
  rw [yonedaEquiv_symm_comp',
    yonedaEquiv_symm_comp', coord j]

/-- Thinness passes to products, with the relation taken coordinatewise. -/
def thinPi {ι : Type}
    (F : ι → SSet.{0})
    (th : ∀ j, Thin (F j)) :
    Thin (∏ᶜ F) where
  R v w := ∀ j,
    (th j).R ((Pi.π F j).app _ v)
      ((Pi.π F j).app _ w)
  sep B φ ψ agree :=
    Pi.hom_ext _ _ fun j =>
      (th j).sep _ _ fun v => by
        rw [comp_app_apply, comp_app_apply, agree]
  rel γ j := (th j).rel_app (Pi.π F j) γ
  trans r r' j := (th j).trans (r j) (r' j)
  lift φ hφ :=
    Pi.lift fun j =>
      (th j).lift (fun v => (Pi.π F j).app _ (φ v))
        fun γ => hφ γ j
  lift_app φ hφ v :=
    pi_vertex_ext fun j => by
      rw [← comp_app_apply, Pi.lift_π,
        (th j).lift_app]

/-- Coordinate number `k` of an object, with the value `⊤` when `k` is out of range. -/
def Obj.val (a : Obj) (i : ℕ) : Bool :=
  if hi : i < a.n then a.c ⟨i, hi⟩ else true

theorem obj_eq_of_n (a : Obj)
    {n : ℕ} (size : a.n = n) :
    (⟨n, fun j => a.val j⟩ : Obj) =
      a := by
  rcases a with ⟨l, c⟩
  subst size
  congr 1
  funext j
  simp [Obj.val, j.isLt]

theorem val_le_of_arrow {a b : Obj}
    {n : ℕ} (φ : a ⟶ b)
    (hφ : Arrow.mk (P.map φ) =
      Arrow.mk (𝟙 (FinPointed.of n)))
    (i : ℕ) :
    a.val i ≤ b.val i := by
  obtain ⟨ha, hb, hid⟩ :=
    (Arrow.mk_eq_mk_iff _ _).1 hφ
  obtain ⟨na, ca⟩ := a
  obtain ⟨nb, cb⟩ := b
  change na = n at ha
  change nb = n at hb
  subst ha hb
  simp only [Category.id_comp] at hid
  have good := φ.2
  change P.map φ = 𝟙 _ at hid
  rw [show φ.1 = 𝟙 _ from hid] at good
  unfold Obj.val
  split_ifs with hi
  · refine Bool.le_iff_imp.2 fun holds =>
      good ⟨i, hi⟩ fun j hj => ?_
    have hji : j = ⟨i, hi⟩ :=
      Option.some_injective _ hj
    rw [hji]
    exact holds
  · exact le_rfl

/-- The truth value `a`, as a vertex of `N(Bool)`. -/
def nv (t : Bool) :
    (nerve Bool) _⦋0⦌ :=
  nerveEquiv.symm t

theorem thinNerve_R_iff {Q : Type}
    [Preorder Q] (p q : Q) :
    (thinNerve Q).R
        (nerveEquiv.symm p)
        (nerveEquiv.symm q) ↔
      p ≤ q := by
  change nerveEquiv (nerveEquiv.symm p) ≤
    nerveEquiv (nerveEquiv.symm q) ↔ p ≤ q
  rw [Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The type of `n`-tuples of truth values, carrying the pointwise order. -/
def Tup (k : ℕ) : Type :=
  Fin k → Bool

instance (k : ℕ) :
    PartialOrder (Tup k) :=
  inferInstanceAs (PartialOrder (Fin k → Bool))

variable (n : ℕ)

/-- `C^{×,⟨n⟩}`, the fibre of `q` over `⟨n⟩`. -/
abbrev Fib : SSet.{0} :=
  fiber proj (finPointedNerveVertex n)

/-- The `n`-fold power `Cⁿ` of `C = N(Bool)`. -/
abbrev Pow : SSet.{0} :=
  ∏ᶜ fun _ : ULift.{0} (Fin n) =>
    nerve Bool

/-- The `i`-th coordinate projection `Cⁿ ⟶ C`. -/
abbrev powπ
    (j : ULift.{0} (Fin n)) :
    Pow n ⟶ nerve Bool :=
  Pi.π
    (fun _ : ULift.{0} (Fin n) => nerve Bool) j

/-- The power `Cⁿ` is thin, being a product of nerves of a poset. -/
def thinPow :
    Thin (Pow n) :=
  thinPi _ fun _ => thinNerve Bool

variable {n}

/-- The object of `Bool^{×,Fin∗}` underlying a vertex of the fibre. -/
def fibObj (p : (Fib n) _⦋0⦌) : Obj :=
  ((pullback.fst _ _ : Fib n ⟶ total).app _ p).obj 0

theorem fibObj_n (p : (Fib n) _⦋0⦌) :
    (fibObj p).n = n := by
  have over :=
    pullback_cond_app proj
      (const (finPointedNerveVertex n)) p
  exact congrArg
    (fun t : finPointedNerve.{0} _⦋0⦌ => t.down.obj 0) over

theorem fib_edge (γ : (Fib n) _⦋1⦌) :
    Arrow.mk (P.map
        ((pullback.fst _ _ : Fib n ⟶ total).app _ γ).hom) =
      Arrow.mk
        (𝟙 (FinPointed.of n)) := by
  have over :=
    pullback_cond_app proj
      (const (finPointedNerveVertex n)) γ
  exact (congrArg
    (fun t : finPointedNerve.{0} _⦋1⦌ =>
      Arrow.mk t.down.hom) over).trans rfl

theorem fibObj_vtx (γ : (Fib n) _⦋1⦌)
    (j : Fin 2) :
    fibObj (vtx γ j) =
      ((pullback.fst _ _ : Fib n ⟶ total).app _ γ).obj j := by
  rw [fibObj, vtx_app]
  rfl

/-- The vertex of `Cⁿ` whose coordinates are the `aᵢ`. -/
def powVertex (t : Fin n → Bool) :
    (Pow n) _⦋0⦌ :=
  SSet.yonedaEquiv
    (Pi.lift fun j : ULift.{0} (Fin n) =>
      SSet.yonedaEquiv.symm (nv (t j.down)))

theorem powVertex_π (t : Fin n → Bool)
    (j : ULift.{0} (Fin n)) :
    (powπ n j).app _ (powVertex t) =
      nv (t j.down) := by
  rw [powVertex, ← yonedaEquiv_comp,
    Pi.lift_π, Equiv.apply_symm_apply]

theorem segal_mono (γ : (Fib n) _⦋1⦌) :
    (thinPow n).R
      (powVertex fun i => (fibObj (vtx γ 0)).val i)
      (powVertex fun i => (fibObj (vtx γ 1)).val i) := by
  intro j
  change (thinNerve Bool).R
    ((powπ n j).app _ _) ((powπ n j).app _ _)
  rw [powVertex_π, powVertex_π, nv, nv,
    thinNerve_R_iff, fibObj_vtx, fibObj_vtx]
  exact val_le_of_arrow _ (fib_edge γ) _

/-- The Segal map `C^{×,⟨n⟩} ⟶ Cⁿ`, which reads off the coordinates `(xᵢ)` of `x`. -/
def segal (k : ℕ) :
    Fib k ⟶ Pow k :=
  (thinPow k).lift
    (fun p => powVertex fun j => (fibObj p).val j)
    segal_mono

theorem segal_app (p : (Fib n) _⦋0⦌)
    (j : ULift.{0} (Fin n)) :
    (powπ n j).app _ ((segal n).app _ p) =
      nv ((fibObj p).val j.down) := by
  rw [segal, Thin.lift_app,
    powVertex_π]

/-- The functor from the poset of `n`-tuples to `Bool^{×,Fin∗}` which lands over `⟨n⟩`. -/
def incl (k : ℕ) :
    Tup k ⥤ Obj where
  obj c := ⟨k, c⟩
  map {c d} φ :=
    ⟨𝟙 _, fun j all => by
      have below :=
        (show ∀ i, c i ≤ d i from leOfHom φ) j
      rw [Bool.le_iff_imp] at below
      exact below (all j rfl)⟩
  map_id _ := rfl
  map_comp _ _ :=
    Subtype.ext (Category.id_comp _).symm

/-- The truth values making up a vertex of `Cⁿ`. -/
def tupOf (v : (Pow n) _⦋0⦌) : Tup n :=
  fun j => nerveEquiv ((powπ n ⟨j⟩).app _ v)

theorem powToNerve_mono (γ : (Pow n) _⦋1⦌) :
    (thinNerve (Tup n)).R
      (nerveEquiv.symm (tupOf (vtx γ 0)))
      (nerveEquiv.symm (tupOf (vtx γ 1))) := by
  refine (thinNerve_R_iff _ _).2 ?_
  exact fun j =>
    (thinNerve Bool).rel_app (powπ n ⟨j⟩) γ

/-- The comparison of `Cⁿ` with the nerve of the poset of `n`-tuples. -/
def powToNerve (k : ℕ) :
    Pow k ⟶ nerve (Tup k) :=
  (thinNerve _).lift
    (fun v => nerveEquiv.symm (tupOf v))
    powToNerve_mono

/-- The resulting map from `Cⁿ` to the total space `C^{×,Fin∗}`. -/
def powToTotal (k : ℕ) :
    Pow k ⟶ total :=
  powToNerve k ≫ nerveMap (incl k)

theorem powToTotal_proj (k : ℕ) :
    powToTotal k ≫ proj =
      stdSimplex.isTerminalObj₀.from _ ≫
        const (finPointedNerveVertex k) := by
  -- maps into the lifted nerve may be compared after removing the lift
  have cancel : ∀ {Z : SSet.{0}}
      (φ ψ : Z ⟶ finPointedNerve.{0}),
      φ ≫ down (nerve FinPointed) = ψ ≫ down _ →
        φ = ψ := fun φ ψ same => by
    simpa only [Category.assoc, down_up, Category.comp_id]
      using congrArg (· ≫ up _) same
  exact cancel _ _ (nerve_hom_ext fun _ => rfl)

/-- The map `Cⁿ ⟶ C^{×,⟨n⟩}` inverse to the Segal map. -/
def segalInv (k : ℕ) :
    Pow k ⟶ Fib k :=
  pullback.lift (powToTotal k)
    (stdSimplex.isTerminalObj₀.from _)
    (powToTotal_proj k)

theorem powToTotal_obj (v : (Pow n) _⦋0⦌) :
    ((powToTotal n).app _ v).obj 0 =
      ⟨n, fun j =>
        nerveEquiv ((powπ n ⟨j⟩).app _ v)⟩ := by
  have onVertex :
      (powToNerve n).app _ v =
        nerveEquiv.symm (tupOf v) :=
    (thinNerve (Tup n)).lift_app
      _ powToNerve_mono v
  change (incl n).obj
    (nerveEquiv ((powToNerve n).app _ v)) = _
  rw [onVertex, Equiv.apply_symm_apply]
  rfl

theorem fibObj_segalInv (v : (Pow n) _⦋0⦌) :
    fibObj ((segalInv n).app _ v) =
      ⟨n, fun j =>
        nerveEquiv ((powπ n ⟨j⟩).app _ v)⟩ := by
  rw [fibObj, ← comp_app_apply, segalInv,
    pullback.lift_fst, powToTotal_obj]

theorem segal_powToTotal_obj
    (p : (Fib n) _⦋0⦌) :
    ((powToTotal n).app _
        ((segal n).app _ p)).obj 0 =
      fibObj p := by
  have coords :
      (fun i : Fin n =>
        nerveEquiv ((powπ n ⟨i⟩).app _ ((segal n).app _ p))) =
      fun i : Fin n => (fibObj p).val i := by
    funext j
    rw [segal_app, nv,
      Equiv.apply_symm_apply]
  rw [powToTotal_obj, coords]
  exact obj_eq_of_n _ (fibObj_n p)

theorem ca1_ext
    {F G : ComposableArrows Obj 1}
    (h₀ : F.obj 0 = G.obj 0)
    (h₁ : F.obj 1 = G.obj 1)
    (hP : Arrow.mk (P.map F.hom) =
      Arrow.mk (P.map G.hom)) :
    F = G := by
  obtain ⟨a, b, u, rfl⟩ :=
    ComposableArrows.mk₁_surjective F
  obtain ⟨a', b', w, rfl⟩ :=
    ComposableArrows.mk₁_surjective G
  change a = a' at h₀
  change b = b' at h₁
  subst h₀ h₁
  have same : u = w :=
    Subtype.ext
      (arrow_eq (φ := P.map u) (ψ := P.map w) hP)
  rw [same]

instance isIso_segal :
    IsIso (segal n) := by
  have left : segal n ≫ segalInv n = 𝟙 (Fib n) := by
    refine pullback.hom_ext ?_
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.id_comp, Category.assoc,
      segalInv, pullback.lift_fst]
    have ends (γ : (Fib n) _⦋1⦌) (j : Fin 2) :
        ((segal n ≫ powToTotal n).app _ γ).obj j =
          fibObj (vtx γ j) := by
      rw [← segal_powToTotal_obj]
      change _ =
        ((segal n ≫ powToTotal n).app _ (vtx γ j)).obj 0
      rw [vtx_app]
      rfl
    refine nerve_hom_ext fun γ =>
      ca1_ext ?_ ?_ ?_
    · rw [ends, fibObj_vtx]
    · rw [ends, fibObj_vtx]
    · exact Eq.trans
        (b := Arrow.mk (𝟙 (FinPointed.of n)))
        rfl (fib_edge γ).symm
  have right : segalInv n ≫ segal n = 𝟙 (Pow n) := by
    refine (thinPow n).sep _ _ fun v =>
      pi_vertex_ext fun j => ?_
    rw [comp_app_apply, segal_app,
      fibObj_segalInv]
    change nv (Obj.val ⟨n, _⟩ j.down) = _
    rw [Obj.val, dif_pos j.down.isLt]
    refine nerveEquiv.symm_apply_apply _
  exact ⟨segalInv n, left, right⟩

theorem pr_push_proj (a : Obj)
    {m : ℕ}
    (φ : FinPointed.of a.n ⟶ FinPointed.of m)
    (i : Fin n)
    (hφ : Arrow.mk φ =
      Arrow.mk (FinPointed.proj n i)) :
    Pr.obj (pushObj a φ) =
      a.val i := by
  obtain ⟨hsrc, htgt, hmap⟩ :=
    (Arrow.mk_eq_mk_iff _ _).1 hφ
  obtain ⟨len, tup⟩ := a
  change len = n at hsrc
  change m = 1 at htgt
  subst hsrc htgt
  simp only [eqToHom_refl, Category.id_comp,
    Category.comp_id] at hmap
  subst hmap
  have inert : ∀ k, ap (FinPointed.proj len i) k =
      if k = i then some 0 else none :=
    fun _ => rfl
  change decide (∀ j : Fin 1,
    decide (∀ k, ap (FinPointed.proj len i) k = some j →
      tup k = true) = true) =
    if h : (i : ℕ) < len then tup ⟨i, h⟩ else true
  rw [dif_pos i.isLt]
  simp only [inert, Fin.forall_fin_one, Fin.eta]
  cases hi : tup i <;> simp [hi]

theorem product_δ_zero {A B : Obj}
    (φ : A ⟶ B) :
    product.app _ (total.δ 0 (edge φ)) =
      nv (Pr.obj B) := by
  refine ComposableArrows.ext₀ ?_
  exact rfl

theorem inert_target
    (j : Fin n) (A : Obj)
    (γ : total _⦋1⦌)
    (source : total.δ 1 γ =
      ComposableArrows.mk₀ A)
    (over : proj.app _ γ =
      finPointedInertEdge n j)
    (cocart : IsCocartesianEdge proj γ) :
    product.app _ (total.δ 0 γ) =
      nv (A.val j) := by
  obtain ⟨S, T, φ, rfl⟩ :=
    ComposableArrows.mk₁_surjective γ
  have hS : S = A :=
    congrArg (fun w : ComposableArrows Obj 0 => w.obj 0) source
  subst hS
  rw [product_δ_zero, pr_target φ cocart]
  refine congrArg nv (pr_push_proj _ _ j ?_)
  exact congrArg
    (fun w : finPointedNerve.{0} _⦋1⦌ => Arrow.mk w.down.hom)
    ((proj_edge φ).symm.trans over)

theorem segal_inert
    (j : Fin n) (p : (Fib n) _⦋0⦌)
    (γ : total _⦋1⦌)
    (source : total.δ 1 γ =
      (pullback.fst proj
        (const (X := Δ[0]) (finPointedNerveVertex n))).app _ p)
    (over : proj.app _ γ =
      finPointedInertEdge n j)
    (cocart : IsCocartesianEdge proj γ) :
    (nerve Bool).VertexIso
      ((segal n ≫ Pi.π _ ⟨j⟩).app _ p)
      (product.app _ (total.δ 0 γ)) := by
  have target := inert_target j (fibObj p) γ
    (source.trans (ComposableArrows.ext₀ rfl)) over cocart
  rw [target, comp_app_apply]
  erw [segal_app]
  exact ⟨Iso.refl _⟩

theorem stdSimplex_one_mono
    (γ : (Δ[1] : SSet.{0}) _⦋1⦌) :
    stdSimplex.obj₀Equiv (vtx γ 0) ≤
      stdSimplex.obj₀Equiv (vtx γ 1) := by
  have mono := (stdSimplex.asOrderHom γ).monotone
  exact mono (Fin.zero_le _)

/-- The poset `Cⁿ × [1]` on which the transport homotopy is defined. -/
def TrIdx (k : ℕ) : Type :=
  Tup k × Fin 2

instance (k : ℕ) :
    PartialOrder (TrIdx k) :=
  inferInstanceAs (PartialOrder (Tup k × Fin 2))

end BoolModel.Model

namespace BoolModel.Model

open NerveTools ThinTools

variable {n : ℕ}

/-- Object part of the transport homotopy: at time `0` the tuple `c` itself, as `(⟨n⟩, c)`, and
at time `1` its pushforward `ρⁱ_! (⟨n⟩, c)`. -/
def trObj (j : Fin n) :
    TrIdx n → Obj
  | Prod.mk c ⟨0, _⟩ => ⟨n, c⟩
  | Prod.mk c ⟨_ + 1, _⟩ =>
    pushObj ⟨n, c⟩ (FinPointed.proj n j)

theorem good01 (j : Fin n)
    {a b : Tup n} (hab : a ≤ b) :
    Good ⟨n, a⟩
      (pushObj ⟨n, b⟩ (FinPointed.proj n j))
      (FinPointed.proj n j) :=
  fun _ ha => by
    refine decide_eq_true fun k hk => ?_
    exact Bool.le_iff_imp.1 (hab k) (ha k hk)

theorem good11 (j : Fin n)
    {a b : Tup n} (hab : a ≤ b) :
    Good
      (pushObj ⟨n, a⟩ (FinPointed.proj n j))
      (pushObj ⟨n, b⟩ (FinPointed.proj n j))
      (𝟙 _) :=
  fun l ha => by
    refine decide_eq_true fun k hk => ?_
    exact Bool.le_iff_imp.1 (hab k)
      (of_decide_eq_true (ha l rfl) k hk)

/-- Morphism part of the transport homotopy. -/
def trHom (j : Fin n) :
    ∀ x y : TrIdx n, x ≤ y →
      (trObj j x ⟶ trObj j y)
  | Prod.mk _ ⟨0, _⟩, Prod.mk _ ⟨0, _⟩, hxy =>
    (incl n).map (homOfLE hxy.1)
  | Prod.mk _ ⟨0, _⟩, Prod.mk _ ⟨_ + 1, _⟩, hxy =>
    ⟨FinPointed.proj n j, good01 j hxy.1⟩
  | Prod.mk _ ⟨_ + 1, _⟩, Prod.mk _ ⟨0, _⟩, hxy =>
    absurd (Fin.le_def.1 hxy.2) (Nat.not_succ_le_zero _)
  | Prod.mk _ ⟨_ + 1, _⟩, Prod.mk _ ⟨_ + 1, _⟩, hxy =>
    ⟨𝟙 _, good11 j hxy.1⟩

end BoolModel.Model

namespace BoolModel

open Simplicial

namespace Model

open NerveTools ThinTools

variable {n : ℕ}

/-- The functor `Cⁿ × [1] ⥤ C^{×,Fin∗}` which transports tuples along `ρⁱ`. -/
def trFun (j : Fin n) :
    TrIdx n ⥤ Obj where
  obj := trObj j
  map φ := trHom j _ _ (leOfHom φ)
  map_id x := by
    obtain ⟨c, ⟨_ | _, _⟩⟩ := x <;> rfl
  map_comp {x y z} φ ψ := by
    obtain ⟨c₀, ⟨_ | _, _⟩⟩ := x <;>
      obtain ⟨c₁, ⟨_ | _, _⟩⟩ := y <;>
      obtain ⟨c₂, ⟨_ | _, _⟩⟩ := z
    all_goals first
      | exact Subtype.ext
          (Category.id_comp _).symm
      | exact Subtype.ext
          (Category.comp_id _).symm
      | exact absurd (Fin.le_def.1 (leOfHom φ).2)
          (Nat.not_succ_le_zero _)
      | exact absurd (Fin.le_def.1 (leOfHom ψ).2)
          (Nat.not_succ_le_zero _)

/-- A vertex `(x, t)` of `C^{×,⟨n⟩} × Δ[1]` gives the element `(segal x, t)` of `Cⁿ × [1]`. -/
def trVertex
    (p : (Fib n ⊗ Δ[1]) _⦋0⦌) : TrIdx n :=
  (tupOf ((segal n).app _ p.1),
    stdSimplex.obj₀Equiv p.2)

theorem tr_mono
    (γ : (Fib n ⊗ Δ[1]) _⦋1⦌) :
    (thinNerve (TrIdx n)).R
      (nerveEquiv.symm (trVertex (vtx γ 0)))
      (nerveEquiv.symm (trVertex (vtx γ 1))) := by
  rw [thinNerve_R_iff]
  refine ⟨fun k => ?_, stdSimplex_one_mono γ.2⟩
  have coord := (thinNerve Bool).rel_app
    (powπ n ⟨k⟩) ((segal n).app _ γ.1)
  rw [← vtx_app, ← vtx_app] at coord
  exact coord

/-- For the Bool model, the homotopy `C^{×,⟨n⟩} × Δ[1] ⟶ C^{×,Fin∗}` given by transport
along `ρⁱ`. -/
def transport (k : ℕ) (j : Fin k) :
    Fib k ⊗ Δ[1] ⟶ total :=
  (thinNerve (TrIdx k)).lift
      (fun p => nerveEquiv.symm (trVertex p)) tr_mono ≫
    nerveMap (trFun j)

theorem segal_powToTotal :
    segal n ≫ powToTotal n =
      pullback.fst _ _ := by
  have ends : ∀ (γ : (Fib n) _⦋1⦌) (t : Fin 2),
      ((segal n ≫ powToTotal n).app _ γ).obj t =
        fibObj (vtx γ t) := by
    intro γ t
    rw [← segal_powToTotal_obj]
    change _ =
      ((segal n ≫ powToTotal n).app _ (vtx γ t)).obj 0
    rw [vtx_app]
    rfl
  refine nerve_hom_ext fun γ =>
    ca1_ext ?_ ?_ ?_
  · exact (ends γ 0).trans (fibObj_vtx γ 0)
  · exact (ends γ 1).trans (fibObj_vtx γ 1)
  · refine Eq.trans
      (b := Arrow.mk (𝟙 (FinPointed.of n))) ?_ (fib_edge γ).symm
    exact rfl

/-- The inclusion of `Cⁿ` at time `0`, sending `c` to `(c, 0)`. -/
def trι₀ (k : ℕ) :
    Tup k ⥤ TrIdx k :=
  (show Monotone fun c : Tup k => ((c, 0) : TrIdx k) from
    fun _ _ hcd => ⟨hcd, le_rfl⟩).functor

theorem transport_zero (j : Fin n) :
    lift (𝟙 (Fib n))
        (const (stdSimplex.obj₀Equiv.symm 0)) ≫
      transport n j =
    pullback.fst _ _ := by
  have start :
      lift (𝟙 (Fib n)) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (thinNerve (TrIdx n)).lift
          (fun p => nerveEquiv.symm (trVertex p)) tr_mono =
      segal n ≫ powToNerve n ≫ nerveMap (trι₀ n) := by
    refine (thinNerve (TrIdx n)).sep _ _ fun p => ?_
    apply nerveEquiv.injective
    have onPow :
        (powToNerve n).app _ ((segal n).app _ p) =
          nerveEquiv.symm (tupOf ((segal n).app _ p)) :=
      (thinNerve (Tup n)).lift_app
        _ powToNerve_mono _
    have onLift := (thinNerve (TrIdx n)).lift_app
      (fun w => nerveEquiv.symm (trVertex w)) tr_mono
      ((lift (𝟙 (Fib n))
        (const (stdSimplex.obj₀Equiv.symm 0))).app _ p)
    rw [comp_app_apply, onLift, Equiv.apply_symm_apply,
      comp_app_apply, comp_app_apply, onPow]
    show (tupOf ((segal n).app _ p),
        stdSimplex.obj₀Equiv ((const _).app _ p)) =
      (trι₀ n).obj
        (nerveEquiv (nerveEquiv.symm (tupOf ((segal n).app _ p))))
    rw [const_app_zero,
      Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    rfl
  rw [transport, ← Category.assoc, start]
  exact segal_powToTotal

theorem ca1_ext' {K : Type} [Category.{0} K]
    {F G : ComposableArrows K 1}
    (same : Arrow.mk F.hom = Arrow.mk G.hom) :
    F = G := by
  obtain ⟨left, right, square⟩ :=
    (Arrow.mk_eq_mk_iff _ _).1 same
  refine ComposableArrows.ext₁ left right ?_
  exact square

theorem trFun_P_arrow (j : Fin n)
    (x y : TrIdx n) (hxy : x ≤ y) :
    Arrow.mk (P.map
        ((trFun j).map (homOfLE hxy))) =
      Arrow.mk
        ((ComposableArrows.mk₁ (FinPointed.proj n j)).map
          (homOfLE hxy.2)) := by
  have loop : ∀ (t : Fin 2) (ht : t ≤ t),
      homOfLE ht = 𝟙 t := fun _ _ => rfl
  obtain ⟨c, s⟩ := x
  obtain ⟨d, t⟩ := y
  fin_cases s <;> fin_cases t
  · exact congrArg Arrow.mk
      (by rw [loop, CategoryTheory.Functor.map_id]; rfl)
  · rfl
  · exact absurd (Fin.le_def.1 hxy.2)
      (Nat.not_succ_le_zero _)
  · exact congrArg Arrow.mk
      (by rw [loop, CategoryTheory.Functor.map_id]; rfl)

theorem transport_proj (j : Fin n) :
    transport n j ≫ proj =
      snd _ _ ≫
        SSet.yonedaEquiv.symm (finPointedInertEdge n j) := by
  -- the lift of the nerve can be removed before comparing
  have cancel : ∀ {Z : SSet.{0}}
      (φ ψ : Z ⟶ finPointedNerve.{0}),
      φ ≫ down (nerve FinPointed) = ψ ≫ down _ →
        φ = ψ := by
    intro Z φ ψ same
    simpa only [Category.assoc, down_up, Category.comp_id]
      using congrArg (· ≫ up _) same
  refine cancel _ _
    (nerve_hom_ext fun γ => ca1_ext' ?_)
  have below := (thinNerve_R_iff _ _).1 (tr_mono γ)
  exact trFun_P_arrow j _ _ below

theorem transport_cocartesian
    (j : Fin n) (p : (Fib n) _⦋0⦌) :
    IsCocartesianEdge proj
      (SSet.yonedaEquiv
        (lift (const p) (𝟙 Δ[1]) ≫ transport n j)) := by
  have corner (t : Fin 2) :
      trVertex (vtx (SSet.yonedaEquiv
          (lift (const p) (𝟙 Δ[1]))) t) =
        (tupOf ((segal n).app _ p), t) := by
    rw [vtx_yonedaEquiv]
    exact Prod.ext
      (congrArg (fun w => tupOf ((segal n).app _ w))
        (const_app_zero (S := Δ[1]) p
          (stdSimplex.obj₀Equiv.symm t)))
      (stdSimplex.obj₀Equiv.{0}.apply_symm_apply t)
  have isPush :
      SSet.yonedaEquiv
          (lift (const p) (𝟙 Δ[1]) ≫ transport n j) =
        edge (pushHom ⟨n, tupOf ((segal n).app _ p)⟩
          (FinPointed.proj n j)) := by
    rw [SSet.yonedaEquiv_comp]
    refine ca1_ext ?_ ?_ ?_
    · change trObj j (trVertex (vtx (SSet.yonedaEquiv
        (lift (const p) (𝟙 Δ[1]))) 0)) = _
      rw [corner]
      rfl
    · change trObj j (trVertex (vtx (SSet.yonedaEquiv
        (lift (const p) (𝟙 Δ[1]))) 1)) = _
      rw [corner]
      rfl
    · exact (trFun_P_arrow j _ _
        ((thinNerve_R_iff _ _).1 (tr_mono _))).trans rfl
  rw [isPush]
  exact isCocartesianEdge_comp_up _ _
    (isCocartesianEdge_nerveMap _ _
      (isStrongCocart_pushHom _ _))

theorem segal_transport (j : Fin n) :
    segal n ≫ Pi.π _ ⟨j⟩ =
      lift (𝟙 (Fib n))
          (const (stdSimplex.obj₀Equiv.symm 1)) ≫
        transport n j ≫ product := by
  refine (thinNerve Bool).sep _ _ fun p => ?_
  apply nerveEquiv.injective
  have final :
      trVertex ((lift (𝟙 (Fib n))
          (const (stdSimplex.obj₀Equiv.symm 1))).app _ p) =
        (tupOf ((segal n).app _ p), 1) :=
    Prod.ext rfl <|
      (congrArg stdSimplex.obj₀Equiv
        (const_app_zero (S := Fib n) _ p)).trans <|
        stdSimplex.obj₀Equiv.apply_symm_apply 1
  have onLift := (thinNerve (TrIdx n)).lift_app
    (fun w => nerveEquiv.symm (trVertex w)) tr_mono
    ((lift (𝟙 (Fib n))
      (const (stdSimplex.obj₀Equiv.symm 1))).app _ p)
  show nerveEquiv ((powπ n ⟨j⟩).app _ ((segal n).app _ p)) =
    Pr.obj (trObj j (nerveEquiv
      (((thinNerve (TrIdx n)).lift
          (fun w => nerveEquiv.symm (trVertex w)) tr_mono).app _
        ((lift (𝟙 (Fib n))
          (const (stdSimplex.obj₀Equiv.symm 1))).app _ p))))
  rw [onLift, Equiv.apply_symm_apply, final]
  show _ = Pr.obj
    (pushObj ⟨n, tupOf ((segal n).app _ p)⟩ (FinPointed.proj n j))
  rw [pr_push_proj _ _ j rfl,
    Obj.val, dif_pos j.isLt]
  rfl

theorem pr_obj_of_n_one (A : Obj)
    (hA : A.n = 1) :
    Pr.obj A = A.val 0 := by
  obtain ⟨len, c⟩ := A
  change len = 1 at hA
  subst hA
  show decide (∀ j, c j = true) =
    if h : 0 < 1 then c ⟨0, h⟩ else true
  rw [dif_pos Nat.one_pos]
  cases hc : c 0 <;> simp [Fin.forall_fin_one, hc]

end BoolModel.Model

namespace BoolModel.Model

open NerveTools ThinTools

/-- What is needed to build a transport square over a based map `α : ⟨n⟩ ⟶ ⟨m⟩` with parameters
in a preorder `I`: tuples `s i` over `⟨n⟩` and `t i` over `⟨m⟩`, both monotone in `i`, such that
`α` lifts to a morphism `s i ⟶ t j` whenever `i ≤ j`. -/
structure TrData
    (I : Type) [Preorder I] where
  /-- The number of entries of the source tuples. -/
  n : ℕ
  /-- The number of entries of the target tuples. -/
  m : ℕ
  /-- The map of pointed finite sets under the square. -/
  α :
    FinPointed.of n ⟶
      FinPointed.of m
  /-- The family of tuples over `⟨n⟩`. -/
  s : I → Tup n
  /-- The family of tuples over `⟨m⟩`. -/
  t : I → Tup m
  s_mono : Monotone s
  t_mono : Monotone t
  good : ∀ a b, a ≤ b →
    Good ⟨n, s a⟩ ⟨m, t b⟩ α

variable {I : Type}
variable [Preorder I] (d : TrData I)

/-- The preorder `I × [1]` on which a transport square is defined. -/
def GIdx (K : Type) : Type :=
  K × Fin 2

instance (K : Type) [Preorder K] :
    Preorder (GIdx K) :=
  inferInstanceAs (Preorder (K × Fin 2))

/-- Object part of the transport square: `(⟨n⟩, s i)` at `(i, 0)` and `(⟨m⟩, t i)` at
`(i, 1)`. -/
def gObj :
    GIdx I → Obj
  | Prod.mk i ⟨0, _⟩ => ⟨d.n, d.s i⟩
  | Prod.mk i ⟨_ + 1, _⟩ => ⟨d.m, d.t i⟩

/-- Morphism part of the transport square. -/
def gHom :
    ∀ x y : GIdx I, x ≤ y →
      (gObj d x ⟶ gObj d y)
  | Prod.mk _ ⟨0, _⟩, Prod.mk _ ⟨0, _⟩, hxy =>
    (incl d.n).map (homOfLE (d.s_mono hxy.1))
  | Prod.mk i ⟨0, _⟩, Prod.mk j ⟨_ + 1, _⟩, hxy =>
    ⟨d.α, d.good i j hxy.1⟩
  | Prod.mk _ ⟨_ + 1, _⟩, Prod.mk _ ⟨0, _⟩, hxy =>
    absurd (Fin.le_def.1 hxy.2) (Nat.not_succ_le_zero _)
  | Prod.mk _ ⟨_ + 1, _⟩, Prod.mk _ ⟨_ + 1, _⟩, hxy =>
    (incl d.m).map (homOfLE (d.t_mono hxy.1))

/-- The functor `I × [1] ⥤ Bool^{×,Fin∗}` assembled from the data of a transport square. -/
def gFun :
    GIdx I ⥤ Obj where
  obj := gObj d
  map φ := gHom d _ _ (leOfHom φ)
  map_id x := by
    obtain ⟨i, ⟨_ | _, _⟩⟩ := x <;> rfl
  map_comp {x y z} φ ψ := by
    obtain ⟨i₀, ⟨_ | _, _⟩⟩ := x <;>
      obtain ⟨i₁, ⟨_ | _, _⟩⟩ := y <;>
      obtain ⟨i₂, ⟨_ | _, _⟩⟩ := z
    all_goals first
      | exact Subtype.ext
          (Category.id_comp _).symm
      | exact Subtype.ext
          (Category.comp_id _).symm
      | exact absurd (Fin.le_def.1 (leOfHom φ).2)
          (Nat.not_succ_le_zero _)
      | exact absurd (Fin.le_def.1 (leOfHom ψ).2)
          (Nat.not_succ_le_zero _)

end BoolModel.Model

namespace BoolModel

open Simplicial

namespace Model

open NerveTools ThinTools

variable {I : Type}
variable [Preorder I] (d : TrData I)

/-- If the target of a morphism lies below the pushforward of its source, then the morphism is
strongly coCartesian. -/
theorem isStrongCocart_of_le
    {a b : Obj} (φ : a ⟶ b)
    (back : ∀ j, b.c j = true →
      ∀ i, ap φ.1 i = some j → a.c i = true) :
    IsStrongCocart P φ := by
  intro z ψ θ hθ
  refine ⟨⟨θ, fun k hk => ψ.2 k fun i hi => ?_⟩,
    ⟨Subtype.ext hθ, rfl⟩,
    fun m hm => Subtype.ext hm.2⟩
  have through :
      (P.map ψ).hom.toFun (some i) =
        θ.hom.toFun (ap φ.1 i) := by
    rw [← hθ]
    rfl
  change (P.map ψ).hom.toFun (some i) = some k at hi
  have hit := through.symm.trans hi
  cases image : ap φ.1 i with
  | none =>
    rw [image] at hit
    have based : (none : Option (Fin z.n)) = some k :=
      θ.hom.map_point.symm.trans hit
    exact (Option.some_ne_none k based.symm).elim
  | some j =>
    rw [image] at hit
    exact back j (hk j hit) i image

/-- A vertex `(a, t)` of `A × Δ[1]` gives the element `(σ a, t)` of `I × [1]`. -/
def gVertex {A : SSet.{0}}
    (σ : A ⟶ nerve I)
    (p : (A ⊗ Δ[1]) _⦋0⦌) : GIdx I :=
  (nerveEquiv (σ.app _ p.1),
    stdSimplex.obj₀Equiv p.2)

theorem g_mono {A : SSet.{0}}
    (σ : A ⟶ nerve I)
    (γ : (A ⊗ Δ[1]) _⦋1⦌) :
    (thinNerve (GIdx I)).R
      (nerveEquiv.symm (gVertex σ (vtx γ 0)))
      (nerveEquiv.symm (gVertex σ (vtx γ 1))) := by
  refine (thinNerve_R_iff _ _).2 ?_
  exact ⟨(thinNerve I).rel_app σ γ.1,
    stdSimplex_one_mono γ.2⟩

/-- The homotopy `A × Δ[1] ⟶ Bool^{×,Fin∗}` obtained by pulling a transport square back
along `σ : A ⟶ N(I)`. -/
def gTransport {A : SSet.{0}}
    (σ : A ⟶ nerve I) :
    A ⊗ Δ[1] ⟶ total :=
  (thinNerve (GIdx I)).lift
      (fun v => nerveEquiv.symm (gVertex σ v))
      (g_mono σ) ≫
    nerveMap (gFun d)

/-- The inclusion of `I` into `I × [1]` at height `t`. -/
def gι (t : Fin 2) :
    I ⥤ GIdx I :=
  (show Monotone fun i : I => ((i, t) : GIdx I) from
    fun _ _ below => ⟨below, le_rfl⟩).functor

theorem gTransport_end {A : SSet.{0}}
    (σ : A ⟶ nerve I) (t : Fin 2) :
    lift (𝟙 A)
          (const (stdSimplex.obj₀Equiv.symm t)) ≫
        gTransport d σ =
      σ ≫ nerveMap (gι t ⋙ gFun d) := by
  have slice :
      lift (𝟙 A)
            (const (stdSimplex.obj₀Equiv.symm t)) ≫
          (thinNerve (GIdx I)).lift
            (fun v => nerveEquiv.symm (gVertex σ v))
            (g_mono σ) =
        σ ≫ nerveMap (gι t) := by
    refine (thinNerve (GIdx I)).sep _ _ fun p => ?_
    apply nerveEquiv.injective
    have onLift := (thinNerve (GIdx I)).lift_app
      (fun v => nerveEquiv.symm (gVertex σ v)) (g_mono σ)
      ((lift (𝟙 A)
        (const (stdSimplex.obj₀Equiv.symm t))).app _ p)
    rw [comp_app_apply, onLift,
      Equiv.apply_symm_apply, comp_app_apply]
    show (nerveEquiv (σ.app _ p),
        stdSimplex.obj₀Equiv ((const _).app _ p)) =
      (gι t).obj (nerveEquiv (σ.app _ p))
    rw [const_app_zero,
      Equiv.apply_symm_apply]
    rfl
  rw [gTransport, ← Category.assoc, slice,
    Category.assoc]
  rfl

theorem gFun_P_arrow (x y : GIdx I)
    (hxy : x ≤ y) :
    Arrow.mk
        (P.map ((gFun d).map (homOfLE hxy))) =
      Arrow.mk
        ((ComposableArrows.mk₁ d.α).map
          (homOfLE hxy.2)) := by
  have loop : ∀ (t : Fin 2) (ht : t ≤ t),
      homOfLE ht = 𝟙 t := fun _ _ => rfl
  obtain ⟨i, s⟩ := x
  obtain ⟨j, t⟩ := y
  fin_cases s <;> fin_cases t
  · exact congrArg Arrow.mk
      (by rw [loop, CategoryTheory.Functor.map_id]; rfl)
  · rfl
  · exact absurd (Fin.le_def.1 hxy.2)
      (Nat.not_succ_le_zero _)
  · exact congrArg Arrow.mk
      (by rw [loop, CategoryTheory.Functor.map_id]; rfl)

theorem gTransport_proj {A : SSet.{0}}
    (σ : A ⟶ nerve I) :
    gTransport d σ ≫ proj =
      snd _ _ ≫
        SSet.yonedaEquiv.symm
          (ULift.up (ComposableArrows.mk₁ d.α)) := by
  -- the lift of the nerve can be removed before comparing
  have cancel : ∀ {Z : SSet.{0}}
      (φ ψ : Z ⟶ finPointedNerve.{0}),
      φ ≫ down (nerve FinPointed) = ψ ≫ down _ →
        φ = ψ := by
    intro Z φ ψ same
    simpa only [Category.assoc, down_up, Category.comp_id]
      using congrArg (· ≫ up _) same
  refine cancel _ _
    (nerve_hom_ext fun γ => ca1_ext' ?_)
  have below := (thinNerve_R_iff _ _).1 (g_mono σ γ)
  exact gFun_P_arrow d _ _ below

theorem gTransport_cocartesian
    {A : SSet.{0}} (σ : A ⟶ nerve I)
    (strong : ∀ i : I,
      IsStrongCocart P
        ((gFun d).map
          (homOfLE
            (show ((i, 0) : GIdx I) ≤ (i, 1) from
              ⟨le_rfl, Fin.zero_le _⟩))))
    (p : A _⦋0⦌) :
    IsCocartesianEdge proj
      (SSet.yonedaEquiv
        (lift (const p) (𝟙 Δ[1]) ≫
          gTransport d σ)) := by
  have climb :
      ((nerveEquiv (σ.app _ p), 0) : GIdx I) ≤
        (nerveEquiv (σ.app _ p), 1) :=
    ⟨le_rfl, Fin.zero_le _⟩
  have corner (t : Fin 2) :
      gVertex σ (vtx (SSet.yonedaEquiv
          (lift (const p) (𝟙 Δ[1]))) t) =
        (nerveEquiv (σ.app _ p), t) := by
    have flat :
        (const p : (Δ[1] : SSet.{0}) ⟶ A).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm t) = p :=
      const_app_zero _ _
    rw [vtx_yonedaEquiv]
    exact Prod.ext
      (congrArg (fun w : A _⦋0⦌ => nerveEquiv (σ.app _ w))
        flat)
      (stdSimplex.obj₀Equiv.{0}.apply_symm_apply t)
  have isLift :
      SSet.yonedaEquiv
          (lift (const p) (𝟙 Δ[1]) ≫ gTransport d σ) =
        edge ((gFun d).map (homOfLE climb)) := by
    rw [SSet.yonedaEquiv_comp]
    refine ca1_ext ?_ ?_ ?_
    · change gObj d (gVertex σ (vtx (SSet.yonedaEquiv
        (lift (const p) (𝟙 Δ[1]))) 0)) = _
      rw [corner]
      rfl
    · change gObj d (gVertex σ (vtx (SSet.yonedaEquiv
        (lift (const p) (𝟙 Δ[1]))) 1)) = _
      rw [corner]
      rfl
    · exact (gFun_P_arrow d _ _
        ((thinNerve_R_iff _ _).1 (g_mono σ _))).trans rfl
  rw [isLift]
  exact isCocartesianEdge_comp_up _ _
    (isCocartesianEdge_nerveMap _ _
      (strong _))

end BoolModel.Model

namespace BoolModel

theorem and_mono {p p' q q' : Bool}
    (hp : p ≤ p') (hq : q ≤ q') :
    (p && q) ≤ (p' && q') := by
  revert hp hq
  cases p <;> cases p' <;> cases q <;> cases q' <;> decide

local instance boolMonoidal :
    MonoidalCategory Bool where
  tensorObj a b := a && b
  whiskerLeft a _ _ φ := homOfLE (and_mono le_rfl (leOfHom φ))
  whiskerRight φ b := homOfLE (and_mono (leOfHom φ) le_rfl)
  tensorHom φ ψ := homOfLE (and_mono (leOfHom φ) (leOfHom ψ))
  tensorUnit := true
  associator a b c := eqToIso (Bool.and_assoc a b c)
  leftUnitor a := eqToIso (Bool.true_and a)
  rightUnitor a := eqToIso (Bool.and_true a)
  tensorHom_def := fun _ _ => Subsingleton.elim _ _
  id_tensorHom_id := fun _ _ => Subsingleton.elim _ _
  tensorHom_comp_tensorHom := fun _ _ _ _ => Subsingleton.elim _ _
  whiskerLeft_id := fun _ _ => Subsingleton.elim _ _
  id_whiskerRight := fun _ _ => Subsingleton.elim _ _
  associator_naturality := fun _ _ _ => Subsingleton.elim _ _
  leftUnitor_naturality := fun _ => Subsingleton.elim _ _
  rightUnitor_naturality := fun _ => Subsingleton.elim _ _
  pentagon := fun _ _ _ _ => Subsingleton.elim _ _
  triangle := fun _ _ => Subsingleton.elim _ _

local instance boolSymmetric :
    SymmetricCategory Bool where
  braiding a b := eqToIso (Bool.and_comm a b)
  braiding_naturality_right := fun _ _ _ _ => Subsingleton.elim _ _
  braiding_naturality_left := fun _ _ => Subsingleton.elim _ _
  hexagon_forward := fun _ _ _ => Subsingleton.elim _ _
  hexagon_reverse := fun _ _ _ => Subsingleton.elim _ _
  symmetry := fun _ _ => Subsingleton.elim _ _

local instance boolWeakEquivalences :
    CategoryWithWeakEquivalences Bool :=
  ⟨isomorphisms Bool⟩

local instance boolCofibrations :
    CategoryWithCofibrations Bool :=
  ⟨⊤⟩

local instance boolFibrations :
    CategoryWithFibrations Bool :=
  ⟨⊤⟩

theorem cofibration_bool {a b : Bool}
    (φ : a ⟶ b) : Cofibration φ :=
  ⟨trivial⟩

/-- The factorization of `φ` as the identity of its source (a trivial cofibration) and then `φ`
itself (a fibration). -/
def boolFactTrivCof {a b : Bool}
    (φ : a ⟶ b) :
    (trivialCofibrations Bool).MapFactorizationData
      (fibrations Bool) φ where
  Z := a
  i := 𝟙 a
  p := φ
  hi :=
    ⟨trivial, (isomorphisms Bool).id_mem a⟩
  hp := trivial

/-- The factorization of `φ` as `φ` itself (a cofibration) and then the identity of its target
(a trivial fibration). -/
def boolFactCof {a b : Bool}
    (φ : a ⟶ b) :
    (cofibrations Bool).MapFactorizationData
      (trivialFibrations Bool) φ where
  Z := b
  i := φ
  p := 𝟙 b
  hi := trivial
  hp :=
    ⟨trivial, (isomorphisms Bool).id_mem b⟩

/-- `Bool` with its trivial model structure: all maps are both fibrations and cofibrations, and
only the isomorphisms are weak equivalences. -/
local instance boolModelCategory :
    ModelCategory Bool where
  cm2 := by
    change (isomorphisms Bool).HasTwoOutOfThreeProperty
    infer_instance
  cm3a := by
    change (isomorphisms Bool).IsStableUnderRetracts
    infer_instance
  cm3b := ⟨fun _ _ => by constructor⟩
  cm3c := ⟨fun _ _ => by constructor⟩
  cm4a φ ψ _ hφ _ := by
    have : IsIso φ := hφ.1
    infer_instance
  cm4b φ ψ _ _ hψ := by
    have : IsIso ψ := hψ.1
    infer_instance
  cm5a := ⟨fun φ => ⟨boolFactTrivCof φ⟩⟩
  cm5b := ⟨fun φ => ⟨boolFactCof φ⟩⟩

theorem bool_isIso_ι_of_isIso
    {a₁ b₁ a₂ b₂ : Bool}
    (φ₁ : a₁ ⟶ b₁) (φ₂ : a₂ ⟶ b₂)
    (iso : IsIso φ₁ ∨ IsIso φ₂) :
    IsIso
      (Functor.PushoutObjObj.ofHasPushout
        (curriedTensor Bool) φ₁ φ₂).ι := by
  let sq :=
    Functor.PushoutObjObj.ofHasPushout
      (curriedTensor Bool) φ₁ φ₂
  rcases iso with iso₁ | iso₂
  · have leg := sq.isPushout.isIso_inr_of_isIso
    have whole : IsIso (sq.inr ≫ sq.ι) := by
      rw [sq.inr_ι]
      infer_instance
    exact IsIso.of_isIso_comp_left sq.inr sq.ι
  · have leg := sq.isPushout.isIso_inl_of_isIso
    have whole : IsIso (sq.inl ≫ sq.ι) := by
      rw [sq.inl_ι]
      infer_instance
    exact IsIso.of_isIso_comp_left sq.inl sq.ι

local instance boolMonoidalModel :
    MonoidalModelCategory Bool :=
  ⟨fun _ _ _ _ φ ψ _ _ => ⟨cofibration_bool _, fun w =>
    ⟨bool_isIso_ι_of_isIso φ ψ
      (w.imp (fun h => h.1) (fun h => h.1))⟩⟩⟩

end BoolModel

namespace BoolModel

attribute [local instance]
  boolMonoidal boolSymmetric
  boolWeakEquivalences boolCofibrations boolFibrations
  boolModelCategory boolMonoidalModel

open Simplicial

namespace Model

open NerveTools ThinTools

/-- An object over `⟨1⟩` is determined by its product. -/
theorem obj_one_ext {A B : Obj}
    (hA : A.n = 1) (hB : B.n = 1)
    (same : Pr.obj A = Pr.obj B) :
    A = B := by
  obtain ⟨a, s⟩ := A
  obtain ⟨b, t⟩ := B
  change a = 1 at hA
  change b = 1 at hB
  subst hA hB
  have left := pr_obj_of_n_one ⟨1, s⟩ rfl
  have right := pr_obj_of_n_one ⟨1, t⟩ rfl
  have entry : s 0 = t 0 := by
    have vals := left.symm.trans (same.trans right)
    simpa [Obj.val] using vals
  congr 1
  funext j
  fin_cases j
  exact entry

theorem proj_ap (m : ℕ) (j l : Fin m) :
    ap (FinPointed.proj m j) l =
      if l = j then some 0 else none :=
  rfl

theorem proj_comp_ap {m n : ℕ}
    (θ : FinPointed.of m ⟶ FinPointed.of n)
    (j : Fin n) (l : Fin m)
    (hit : ap (θ ≫ FinPointed.proj n j) l =
      some 0) :
    ap θ l = some j := by
  rw [ap_comp] at hit
  cases image : ap θ l with
  | none =>
    rw [image, ap_none] at hit
    exact absurd hit (by simp)
  | some i =>
    rw [image] at hit
    change (if i = j then some (0 : Fin 1) else none) =
      some 0 at hit
    split_ifs at hit with hij
    exact congrArg some hij

/-- Relative to `Fin∗`, the maps `ρʲ : A ⟶ Aⱼ` exhibit `A` as a product. -/
theorem relProd (A : Obj) :
    IsRelProd P
      (fun j : Fin A.n =>
        pushHom A (FinPointed.proj A.n j)) := by
  intro W θ g hg
  have over : ∀ j, (g j).1 = θ ≫ FinPointed.proj A.n j := hg
  have lifts : Good W A θ := fun j hj => by
    have pushed := (g j).2 ⟨0, Nat.one_pos⟩
      (fun l hl => hj l (proj_comp_ap θ j l
        ((congrArg (fun φ => ap φ l) (over j)).symm.trans hl)))
    exact of_decide_eq_true pushed j
      (by rw [proj_ap, if_pos rfl]; rfl)
  refine ⟨⟨θ, lifts⟩,
    ⟨rfl, fun j => Subtype.ext (over j).symm⟩, ?_⟩
  rintro m ⟨hm, -⟩
  exact Subtype.ext hm

theorem isCocartesianFibration_proj :
    IsCocartesianFibration proj :=
  ⟨innerFibrations_nerveMap _,
    fun x γ hγ => cocartesianLift x γ hγ⟩

theorem isInfinityOperad_proj :
    IsInfinityOperad proj := by
  refine ⟨innerFibrations_nerveMap _,
    fun x γ _ hx => cocartesianLift x γ hx, ?_, ?_⟩
  · -- coCartesian lifts of the `ρʲ` form a relative limit cone
    intro m v γ hv hγ
    obtain ⟨A, rfl⟩ :=
      ComposableArrows.mk₀_surjective v
    have len : A.n = m :=
      congrArg
        (fun w : finPointedNerve.{0} _⦋0⦌ => w.down.obj 0)
        hv
    subst len
    have isPush :
        γ = fun j => edge (pushHom A (FinPointed.proj A.n j)) :=
      funext fun j => by
        obtain ⟨src, over, cocart⟩ := hγ j
        obtain ⟨B, T, φ, hφ⟩ :=
          ComposableArrows.mk₁_surjective (γ j)
        rw [hφ] at src over cocart ⊢
        have hB : B = A :=
          congrArg (fun w : ComposableArrows Obj 0 => w.obj 0) src
        subst hB
        have below := (proj_edge φ).symm.trans over
        have arrow :
            Arrow.mk (P.map φ) =
              Arrow.mk (FinPointed.proj B.n j) :=
          congrArg
            (fun w : finPointedNerve.{0} _⦋1⦌ =>
              Arrow.mk w.down.hom) below
        have lenT : T.n = 1 :=
          congrArg
            (fun w : finPointedNerve.{0} _⦋1⦌ => w.down.obj 1)
            over
        have hT : T = pushObj B (FinPointed.proj B.n j) := by
          refine obj_one_ext lenT rfl ?_
          rw [pr_target φ cocart,
            pr_push_proj B (P.map φ) j arrow,
            pr_push_proj B _ j rfl]
        exact ca1_ext rfl hT (arrow.trans rfl)
    rw [isPush]
    exact isDiscreteRelativeLimit_nerve P _
      (relProd A)
  · -- every family over `⟨1⟩` comes from an object over `⟨m⟩`
    intro m fam hfam
    let A : Obj :=
      ⟨m, fun j => Pr.obj ((fam j).obj 0)⟩
    refine ⟨ComposableArrows.mk₀ A,
      fun j => edge (pushHom A (FinPointed.proj m j)),
      rfl, fun j => ⟨ComposableArrows.ext₀ rfl,
        ComposableArrows.ext₀ ?_,
        proj_edge _,
        isCocartesianEdge_comp_up _ _
          (isCocartesianEdge_nerveMap _ _
            (isStrongCocart_pushHom _ _))⟩⟩
    have single : ((fam j).obj 0).n = 1 :=
      congrArg
        (fun w : finPointedNerve.{0} _⦋0⦌ => w.down.obj 0)
        (hfam j)
    refine obj_one_ext rfl single ?_
    show Pr.obj
      (pushObj A (FinPointed.proj m j)) = _
    rw [pr_push_proj A _ j rfl,
      Obj.val, dif_pos j.isLt]

theorem isSymmetricMonoidal_proj :
    IsSymmetricMonoidalInfinityCategory proj :=
  ⟨isCocartesianFibration_proj,
    isInfinityOperad_proj⟩

end BoolModel.Model

namespace BoolModel

attribute [local instance]
  boolMonoidal boolSymmetric
  boolWeakEquivalences boolCofibrations boolFibrations
  boolModelCategory boolMonoidalModel

open Simplicial

namespace Model

open NerveTools ThinTools

/-- The comparison map from `N(Bool¹)` to the fibre `C^{×,⟨1⟩}`. -/
def tupToFib :
    nerve (Tup 1) ⟶ Fib 1 :=
  pullback.lift
    (nerveMap (incl 1))
    (stdSimplex.isTerminalObj₀.from _)
    (by
      have cancel {Z : SSet.{0}}
          (φ ψ : Z ⟶ finPointedNerve.{0})
          (same : φ ≫ down (nerve FinPointed) = ψ ≫ down _) :
          φ = ψ := by
        simpa only [Category.assoc, down_up, Category.comp_id]
          using congrArg (· ≫ up _) same
      exact cancel _ _ (nerve_hom_ext fun _ => rfl))

/-- The comparison map from the fibre `C^{×,⟨1⟩}` back to `N(Bool¹)`. -/
abbrev fibToTup :
    Fib 1 ⟶ nerve (Tup 1) :=
  segal 1 ≫ powToNerve 1

theorem tupToFib_fst :
    tupToFib ≫ pullback.fst _ _ =
      nerveMap (incl 1) :=
  pullback.lift_fst _ _ _

theorem fibToTup_fst :
    fibToTup ≫ nerveMap (incl 1) =
      pullback.fst _ _ := by
  rw [fibToTup, Category.assoc]
  exact segal_powToTotal

theorem tupToFib_fibToTup :
    tupToFib ≫ fibToTup = 𝟙 _ := by
  refine (thinNerve (Tup 1)).sep _ _ fun v => ?_
  apply nerveEquiv.injective
  have onObj :
      fibObj (tupToFib.app _ v) = ⟨1, v.obj 0⟩ := by
    rw [fibObj, ← comp_app_apply,
      tupToFib_fst]
    rfl
  have onPow :
      (powToNerve 1).app _
          ((segal 1).app _ (tupToFib.app _ v)) =
        nerveEquiv.symm
          (tupOf ((segal 1).app _ (tupToFib.app _ v))) :=
    (thinNerve (Tup 1)).lift_app _
      powToNerve_mono _
  rw [comp_app_apply, comp_app_apply, onPow,
    Equiv.apply_symm_apply]
  change _ = v.obj 0
  funext j
  rw [tupOf, segal_app, nv, Equiv.apply_symm_apply,
    onObj, Obj.val, dif_pos j.isLt]

instance : IsIso tupToFib := by
  refine ⟨⟨fibToTup, tupToFib_fibToTup,
    pullback.hom_ext ?_ <|
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  rw [Category.assoc, tupToFib_fst, Category.id_comp]
  exact fibToTup_fst

/-- The poset of pairs whose entries are one-element tuples of truth values. -/
def TT : Type := Tup 1 × Tup 1

instance : PartialOrder TT :=
  inferInstanceAs
    (PartialOrder (Tup 1 × Tup 1))

/-- Sends a vertex `(x, y)` of `C × C` to the pair of tuples `(π x, π y)`. -/
def pairVertex (w : (Fib 1 ⊗ Fib 1) _⦋0⦌) : TT :=
  (nerveEquiv (fibToTup.app _ w.1), nerveEquiv (fibToTup.app _ w.2))

theorem fib_mono
    (γ : (Fib 1 ⊗ Fib 1) _⦋1⦌) :
    (thinNerve TT).R
      (nerveEquiv.symm <| pairVertex <| vtx γ 0)
      (nerveEquiv.symm <| pairVertex <| vtx γ 1) := by
  rw [thinNerve_R_iff]
  refine ⟨?_, ?_⟩
  · exact (thinNerve (Tup 1)).rel_app fibToTup γ.1
  · exact (thinNerve (Tup 1)).rel_app fibToTup γ.2

/-- The comparison map `C × C ⟶ N(Bool¹ × Bool¹)`, determined by its effect on vertices. -/
def ψ :
    Fib 1 ⊗ Fib 1 ⟶ nerve TT :=
  (thinNerve TT).lift (fun w => nerveEquiv.symm (pairVertex w)) fib_mono

/-- Projection of a pair to its first entry, as a functor. -/
def fstFun : TT ⥤ Tup 1 := (show Monotone fun q : TT => q.1 from fun _ _ hle => hle.1).functor

/-- Projection of a pair to its second entry, as a functor. -/
def sndFun : TT ⥤ Tup 1 := (show Monotone fun q : TT => q.2 from fun _ _ hle => hle.2).functor

theorem ψ_fst : ψ ≫ nerveMap fstFun = fst _ _ ≫ fibToTup := by
  refine (thinNerve (Tup 1)).sep _ _ fun w => ?_
  apply nerveEquiv.injective
  rw [comp_app_apply, ψ]
  erw [(thinNerve TT).lift_app]
  rfl

theorem ψ_snd : ψ ≫ nerveMap sndFun = snd _ _ ≫ fibToTup := by
  refine (thinNerve (Tup 1)).sep _ _ fun w => ?_
  apply nerveEquiv.injective
  rw [comp_app_apply, ψ]
  erw [(thinNerve TT).lift_app]
  rfl

/-- Regards a pair of singletons `(a), (b)` as the tuple `(a, b)` in `Bool²`. -/
def sPair (q : TT) :
    Tup 2 :=
  ![q.1 0, q.2 0]

theorem sPair_mono : Monotone sPair := fun _ _ hle k => by
  fin_cases k
  exacts [hle.1 0, hle.2 0]

theorem bool_true_of_le {x y : Bool}
    (hxy : x ≤ y) (hx : x = true) :
    y = true :=
  (Bool.le_iff_imp.mp hxy) hx

/-- Transport data over `ρ¹ : ⟨2⟩ ⟶ ⟨1⟩`: the pair goes to its first entry. -/
def d₀ : TrData TT where
  n := 2
  m := 1
  α := FinPointed.proj 2 0
  s := sPair
  t q := q.1
  s_mono := sPair_mono
  t_mono _ _ hle := hle.1
  good p q hpq k hk := by
    have hfirst := hk 0 (by fin_cases k; rfl)
    fin_cases k
    exact bool_true_of_le (hpq.1 0) hfirst

/-- Transport data over `ρ² : ⟨2⟩ ⟶ ⟨1⟩`: the pair goes to its second entry. -/
def d₁ : TrData TT where
  n := 2
  m := 1
  α := FinPointed.proj 2 1
  s := sPair
  t q := q.2
  s_mono := sPair_mono
  t_mono _ _ hle := hle.2
  good p q hpq k hk := by
    have hsecond := hk 1 (by fin_cases k; rfl)
    fin_cases k
    exact bool_true_of_le (hpq.2 0) hsecond

/-- Transport data over the fold map `⟨2⟩ ⟶ ⟨1⟩`: the pair goes to its conjunction. -/
def d₂ : TrData TT where
  n := 2
  m := 1
  α :=
    FinPointed.ofPartial (m := 2) (n := 1)
      (fun _ => some 0)
  s := sPair
  t q := fun _ => q.1 0 && q.2 0
  s_mono := sPair_mono
  t_mono _ _ hle _ := and_mono (hle.1 0) (hle.2 0)
  good p q hpq k hk := by
    have hfirst := hk 0 (by fin_cases k; rfl)
    have hsecond := hk 1 (by fin_cases k; rfl)
    change (q.1 0 && q.2 0) = true
    rw [Bool.and_eq_true]
    exact ⟨bool_true_of_le (hpq.1 0) hfirst, bool_true_of_le (hpq.2 0) hsecond⟩

theorem cocart₀ (p : TT) :
    IsStrongCocart P
      ((gFun d₀).map <| homOfLE <|
        show ((p, 0) : GIdx TT) ≤ (p, 1) from
          ⟨le_rfl, Fin.zero_le _⟩) :=
  isStrongCocart_of_le _ fun k hk l hit => by
    fin_cases k
    fin_cases l
    · exact hk
    · change
        ap (FinPointed.proj 2 0) 1 = some 0 at hit
      rw [proj_ap] at hit
      simp at hit

theorem cocart₁ (p : TT) :
    IsStrongCocart P
      ((gFun d₁).map <| homOfLE <|
        show ((p, 0) : GIdx TT) ≤ (p, 1) from
          ⟨le_rfl, Fin.zero_le _⟩) :=
  isStrongCocart_of_le _ fun k hk l hit => by
    fin_cases k
    fin_cases l
    · change
        ap (FinPointed.proj 2 1) 0 = some 0 at hit
      rw [proj_ap] at hit
      simp at hit
    · exact hk

theorem cocart₂ (p : TT) :
    IsStrongCocart P
      ((gFun d₂).map <| homOfLE <|
        show ((p, 0) : GIdx TT) ≤ (p, 1) from
          ⟨le_rfl, Fin.zero_le _⟩) :=
  isStrongCocart_of_le _ fun k hk l _ => by
    have hand : (p.1 0 && p.2 0) = true := hk
    rw [Bool.and_eq_true] at hand
    obtain ⟨hleft, hright⟩ := hand
    fin_cases l
    · exact hleft
    · exact hright

/-- Conjunction `(a, b) ↦ a ∧ b` as a functor: this is the tensor product on singletons. -/
def tensFun :
    TT ⥤ Tup 1 :=
  d₂.t_mono.functor

/-- The functor `⊗ : C × C ⟶ C` belonging to `Bool^{×,Fin∗}`, with its three transports. -/
def tensorFunctor :
    TensorFunctor proj where
  pair :=
    ψ ≫ nerveMap (gι 0 ⋙ gFun d₀)
  tensor :=
    ψ ≫ nerveMap tensFun ≫ tupToFib
  transport_fst :=
    ⟨gTransport d₀ ψ,
      gTransport_end d₀ ψ 0,
      by
        rw [gTransport_end]
        change
          ψ ≫ nerveMap fstFun ≫
            nerveMap (incl 1) = _
        rw [← Category.assoc, ψ_fst,
          Category.assoc, fibToTup_fst],
      gTransport_proj d₀ ψ,
      gTransport_cocartesian d₀ ψ cocart₀⟩
  transport_snd :=
    ⟨gTransport d₁ ψ,
      gTransport_end d₁ ψ 0,
      by
        rw [gTransport_end]
        change
          ψ ≫ nerveMap sndFun ≫
            nerveMap (incl 1) = _
        rw [← Category.assoc, ψ_snd,
          Category.assoc, fibToTup_fst],
      gTransport_proj d₁ ψ,
      gTransport_cocartesian d₁ ψ cocart₁⟩
  transport_tensor :=
    ⟨gTransport d₂ ψ,
      gTransport_end d₂ ψ 0,
      by
        rw [gTransport_end]
        change
          ψ ≫ nerveMap tensFun ≫
            nerveMap (incl 1) = _
        rw [Category.assoc,
          Category.assoc, tupToFib_fst],
      gTransport_proj d₂ ψ,
      gTransport_cocartesian d₂ ψ cocart₂⟩

end BoolModel.Model

namespace BoolModel

attribute [local instance]
  boolMonoidal boolSymmetric
  boolWeakEquivalences boolCofibrations boolFibrations
  boolModelCategory boolMonoidalModel

open Simplicial

open Model NerveTools ThinTools

/-- Maps of simplicial sets preserve invertibility of edges. -/
theorem isInvertibleEdge_map
    {S T : SSet.{0}} {γ : S _⦋1⦌}
    (hγ : S.IsInvertibleEdge γ) (φ : S ⟶ T) :
    T.IsInvertibleEdge (φ.app _ γ) := by
  obtain ⟨J⟩ := hγ
  exact ⟨(J.map φ).ofEq rfl⟩

/-- In a nerve `N(C)`, an edge given by an isomorphism of `C` is invertible. -/
theorem isInvertibleEdge_nerve
    {D : Type} [Category.{0} D]
    (γ : (nerve D) _⦋1⦌)
    (hγ : IsIso (γ.map' 0 1)) :
    (nerve D).IsInvertibleEdge γ := by
  let φ := γ.map' 0 1
  have there :
      Nonempty (Edge.CompStruct
        (nerve.edgeMk φ) (nerve.edgeMk (inv φ))
        (nerve.edgeMk (𝟙 _))) :=
    (nerve.nonempty_compStruct_iff _ _ _).2
      (IsIso.hom_inv_id φ)
  have back :
      Nonempty (Edge.CompStruct
        (nerve.edgeMk (inv φ)) (nerve.edgeMk φ)
        (nerve.edgeMk (𝟙 _))) :=
    (nerve.nonempty_compStruct_iff _ _ _).2
      (IsIso.inv_hom_id φ)
  rw [nerve.edgeMk_id] at there back
  exact ⟨Edge.InvStruct.ofEq
    ⟨nerve.edgeMk (inv φ), there.some, back.some⟩
    (ComposableArrows.mk₁_hom γ)⟩

/-- The full subcategory of cofibrant objects in `Bool`; every object is cofibrant. -/
abbrev BoolC : Type := ObjectProperty.FullSubcategory fun Z : Bool => IsCofibrant Z

/-- The functor taking a truth value `b` to the singleton tuple `(b)`. -/
def constFun : Bool ⥤ Tup 1 :=
  (show Monotone fun a : Bool => (fun _ => a : Tup 1) from fun _ _ hle _ => hle).functor

/-- The functor taking a singleton tuple `(b)` to its entry `b`. -/
def evalFun : Tup 1 ⥤ Bool :=
  (show Monotone fun t : Tup 1 => t 0 from fun _ _ hle => hle 0).functor

/-- The functor `Bool^c ⥤ Bool¹` which induces `N(Bool^c) ⟶ N(Bool¹)`. -/
def locFun :
    BoolC ⥤ Tup 1 :=
  ObjectProperty.ι _ ⋙ constFun

/-- The functor `Bool¹ ⥤ Bool^c` which induces `N(Bool¹) ⟶ N(Bool^c)`. -/
def locInv :
    Tup 1 ⥤ BoolC :=
  ObjectProperty.lift _ evalFun
    (fun _ => cofibration_bool _)

theorem locFun_locInv : locFun ⋙ locInv = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => ?_
  exact (ObjectProperty.ι _).map_injective (Subsingleton.elim _ _)

theorem locInv_locFun :
    locInv ⋙ locFun = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun t => funext fun k => by fin_cases k; rfl)
    fun _ _ _ => Subsingleton.elim _ _

instance : IsIso (nerveMap locFun) := by
  refine ⟨⟨nerveMap locInv, ?_, ?_⟩⟩
  · change nerveMap (locFun ⋙ locInv) = _
    rw [locFun_locInv]
    rfl
  · change nerveMap (locInv ⋙ locFun) = _
    rw [locInv_locFun]
    rfl

/-- The Segal isomorphism `loc` from `N(Bool^c)` to the underlying `C = C^{×,⟨1⟩}`. -/
def loc :
    nerve BoolC ⟶ Fib 1 :=
  nerveMap locFun ≫ tupToFib

instance : IsIso loc := by
  unfold loc
  infer_instance

/-- A cofibrant object `Z`, seen as a vertex of `N(Bool^c)`. -/
abbrev cv (A : BoolC) :
    (nerve BoolC) _⦋0⦌ :=
  ComposableArrows.mk₀ A

/-- The singleton tuple `(b)`, seen as a vertex of `N(Bool¹)`. -/
abbrev tv (t : Bool) :
    (nerve (Tup 1)) _⦋0⦌ :=
  ComposableArrows.mk₀
    (fun _ => t : Tup 1)

theorem fibToTup_loc (A : BoolC) :
    fibToTup.app (op ⦋0⦌)
        (loc.app (op ⦋0⦌) (cv A)) =
      tv A.obj := by
  have collapse : loc ≫ fibToTup = nerveMap locFun := by
    rw [loc, Category.assoc,
      tupToFib_fibToTup, Category.comp_id]
  change (loc ≫ fibToTup).app (op ⦋0⦌) (cv A) = _
  rw [collapse]
  rfl

theorem loc_vertex (A : BoolC) :
    loc.app (op ⦋0⦌) (cv A) =
      tupToFib.app (op ⦋0⦌) (tv A.obj) := by
  rw [loc, comp_app_apply]
  refine congrArg (tupToFib.app _) ?_
  exact ComposableArrows.ext₀ rfl

theorem isLocalizationAt_loc :
    IsLocalizationAt
      (fun γ : (nerve BoolC) _⦋1⦌ =>
        weakEquivalences Bool
          ((ObjectProperty.ι _).map γ.hom))
      loc := by
  have invertible : ∀ γ : (nerve BoolC) _⦋1⦌,
      weakEquivalences Bool ((ObjectProperty.ι _).map γ.hom) →
        (nerve BoolC).IsInvertibleEdge γ := by
    intro γ hw
    have : IsIso ((ObjectProperty.ι _).map γ.hom) := hw
    have hiso : IsIso γ.hom := isIso_of_reflects_iso _ (ObjectProperty.ι _)
    exact isInvertibleEdge_nerve γ hiso
  refine ⟨fun γ hw => isInvertibleEdge_map (invertible γ hw) _, fun E _ => ?_⟩
  have preIso : IsIso ((MonoidalClosed.pre loc).app E) := by
    refine ⟨⟨(MonoidalClosed.pre <| inv loc).app E, ?_, ?_⟩⟩
    · rw [← NatTrans.comp_app,
        ← MonoidalClosed.pre_map,
        IsIso.inv_hom_id, MonoidalClosed.pre_id]
      rfl
    · rw [← NatTrans.comp_app,
        ← MonoidalClosed.pre_map,
        IsIso.hom_inv_id, MonoidalClosed.pre_id]
      rfl
  have hoEquiv :
      (hoFunctor.map
        ((MonoidalClosed.pre loc).app E)).toFunctor.IsEquivalence :=
    (Cat.equivOfIso <| hoFunctor.mapIso <|
      asIso <| (MonoidalClosed.pre loc).app E)
      |>.isEquivalence_functor
  refine ⟨inferInstance, inferInstance, fun G => ⟨fun _ γ hw =>
    isInvertibleEdge_map (invertible γ hw) _, fun _ => ?_⟩⟩
  refine Functor.EssSurj.mem_essImage _ _

/-- The vertex of `C` given by `⊤`, which is the monoidal unit. -/
def unitV :
    (Fib 1) _⦋0⦌ :=
  tupToFib.app (op ⦋0⦌) (tv true)

/-- The morphism `() ⟶ (⊤)` lying over `⟨0⟩ → ⟨1⟩`, whose edge is coCartesian. -/
def unitHom :
    (⟨0, Fin.elim0⟩ : Obj) ⟶
      ⟨1, fun _ => true⟩ :=
  ⟨FinPointed.ofPartial (m := 0) (n := 1) fun k => k.elim0, fun _ _ => rfl⟩

theorem tensor_vertex (A B : BoolC) :
    tensorFunctor.tensor.app (op ⦋0⦌)
        ((loc.app (op ⦋0⦌) (cv A),
          loc.app (op ⦋0⦌) (cv B)) :
          (Fib 1 ⊗ Fib 1) _⦋0⦌) =
      tupToFib.app (op ⦋0⦌)
        (tv (A.obj && B.obj)) := by
  have onPair :
      ψ.app (op ⦋0⦌)
          ((loc.app (op ⦋0⦌) (cv A),
            loc.app (op ⦋0⦌) (cv B)) :
            (Fib 1 ⊗ Fib 1) _⦋0⦌) =
        nerveEquiv.symm
          (pairVertex
            ((loc.app (op ⦋0⦌) (cv A),
              loc.app (op ⦋0⦌) (cv B)) :
              (Fib 1 ⊗ Fib 1) _⦋0⦌)) :=
    (thinNerve TT).lift_app
      _ fib_mono _
  change
    tupToFib.app _
      ((nerveMap tensFun).app _ (ψ.app _ _)) = _
  congr 1
  rw [onPair]
  apply ComposableArrows.ext₀
  change
    tensFun.obj
      ((nerveEquiv
          (fibToTup.app (op ⦋0⦌)
            (loc.app (op ⦋0⦌) (cv A))),
        nerveEquiv
          (fibToTup.app (op ⦋0⦌)
            (loc.app (op ⦋0⦌) (cv B)))) : TT) = _
  rw [fibToTup_loc, fibToTup_loc]
  rfl

end Associative.BoolModel
end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra

open CategoryTheory
open Limits Opposite
open SSet MonoidalCategory
open CartesianMonoidalCategory
open HomotopicalAlgebra

namespace HT.Witnesses.AlgebraicTopology
namespace Quasicategory.Algebra
namespace Associative.PtUnderlying

attribute [local instance]
  BoolModel.boolMonoidal
  BoolModel.boolSymmetric
  BoolModel.boolWeakEquivalences
  BoolModel.boolCofibrations
  BoolModel.boolFibrations
  BoolModel.boolModelCategory
  BoolModel.boolMonoidalModel

open Simplicial
open BoolModel.NerveTools

section AssModel

/-- The object of `Assoc^⊗` corresponding to `⟨n⟩`. -/
abbrev assObj (n : ℕ) : Assoc := n

/-- Given a based map `φ` whose fibre over each `j ≠ ∗` is the single point `pt j`, the morphism
of `Assoc^⊗` over `φ` with the only possible orderings of the fibres. -/
def inertLift {m n : ℕ}
    (φ : FinPointed.of m ⟶ FinPointed.of n)
    (pt : Fin n → Fin m)
    (single : ∀ i j,
      φ.hom.toFun (some i) = some j ↔ i = pt j) :
    Ass.Hom m n where
  toFinPointed := φ
  fibre k := [pt k]
  nodup _ := List.nodup_singleton _
  mem_fibre b k := by rw [List.mem_singleton, single]

/-- The morphism of `Assoc^⊗` over `ρⁱ : ⟨n⟩ → ⟨1⟩`; its one fibre is the list `[i]`. -/
def assLeg (m : ℕ)
    (j : Fin m) :
    Ass.Hom m 1 :=
  inertLift (FinPointed.proj m j) (fun _ => j) fun b k => by
    change (if b = j then some 0 else none) = some k ↔ b = j
    rw [Subsingleton.elim k 0]
    split_ifs with hb <;> simp [hb]

/-- For an inert based map, the fibres away from the basepoint are singletons `{pt j}` for some
function `pt`. -/
theorem exists_inert_section {m n : ℕ}
    (φ : FinPointed.of m ⟶ FinPointed.of n)
    (hφ : FinPointed.inert φ) :
    ∃ pt : Fin n → Fin m, ∀ i j,
      φ.hom.toFun (some i) = some j ↔
        i = pt j := by
  have hpre : ∀ k, ∃ b : Fin m, φ.hom.toFun (some b) = some k := by
    intro k
    obtain ⟨b, hb, -⟩ := hφ k
    cases b with
    | none => exact absurd (φ.hom.map_point.symm.trans hb) (by simp)
    | some b => exact ⟨b, hb⟩
  choose pt hpt using hpre
  refine ⟨pt, fun b k => ⟨fun hb => ?_, fun hb => hb ▸ hpt k⟩⟩
  obtain ⟨_, -, huniq⟩ := hφ k
  have hsome := (huniq (some b) hb).trans (huniq (some (pt k)) (hpt k)).symm
  exact Option.some_injective _ hsome

theorem flatMap_inertLift {m n : ℕ}
    (φ : FinPointed.of m ⟶ FinPointed.of n)
    (pt : Fin n → Fin m)
    (single : ∀ i j,
      φ.hom.toFun (some i) = some j ↔ i = pt j)
    (xs : List (Fin m))
    (defined : ∀ i ∈ xs,
      φ.hom.toFun (some i) ≠ none) :
    (xs.filterMap fun i =>
        φ.hom.toFun (some i)).flatMap
      (fun j => [pt j]) = xs := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    have htail := ih fun c hc => defined c (List.mem_cons_of_mem _ hc)
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (defined b (List.mem_cons_self ..))
    rw [List.filterMap_cons_some (f := fun i => φ.hom.toFun (some i)) hk, List.flatMap_cons,
      htail, ← (single b k).1 hk]
    rfl

/-- An inert based map lifts to a strongly coCartesian morphism of `Assoc^⊗` over `Fin∗`. -/
theorem isStrongCocart_inertLift
    {m n : ℕ}
    (φ : FinPointed.of m ⟶ FinPointed.of n)
    (pt : Fin n → Fin m)
    (single : ∀ i j,
      φ.hom.toFun (some i) = some j ↔
        i = pt j) :
    IsStrongCocart Ass.toFinPointed
      (show assObj m ⟶ assObj n from
        inertLift φ pt single) := by
  intro z ψ θ hθ
  have hpt := fun k : Fin n => (single (pt k) k).2 rfl
  have values : ∀ b, ψ.toFinPointed.hom.toFun b = θ.hom.toFun (φ.hom.toFun b) := fun b =>
    (congrArg (fun χ : FinPointed.of m ⟶ _ => χ.hom.toFun b) hθ).symm
  -- `φ` keeps the fibres of `ψ` away from the basepoint
  have defined : ∀ l, ∀ b ∈ ψ.fibre l, φ.hom.toFun (some b) ≠ none := by
    intro l b hb hnone
    have hl := (ψ.mem_fibre b l).1 hb
    rw [values, hnone] at hl
    exact absurd (θ.hom.map_point.symm.trans hl) (by simp only [reduceCtorEq, not_false_eq_true])
  let factor : Ass.Hom n z :=
    { toFinPointed := θ
      fibre l := (ψ.fibre l).filterMap fun b => φ.hom.toFun (some b)
      nodup l := (ψ.nodup l).filterMap fun b c k hb hc =>
        ((single b k).1 hb).trans ((single c k).1 hc).symm
      mem_fibre k l := by
        rw [List.mem_filterMap]
        refine ⟨?_, fun hl => ⟨pt k, (ψ.mem_fibre _ _).2 ?_, hpt k⟩⟩
        · rintro ⟨b, hb, hk⟩
          have hl := (ψ.mem_fibre b l).1 hb
          rwa [values, hk] at hl
        · rw [values, hpt, hl] }
  refine ⟨factor, ⟨Ass.Hom.ext hθ
    (funext fun l => flatMap_inertLift φ pt single _ (defined l)), rfl⟩, ?_⟩
  rintro rival ⟨hfac, hbase⟩
  have fibres : ∀ l, (rival.fibre l).flatMap (fun k => [pt k]) = ψ.fibre l := fun l =>
    congrArg (fun χ : Ass.Hom m z => χ.fibre l) hfac
  refine Ass.Hom.ext hbase (funext fun l => ?_)
  change rival.fibre l = (ψ.fibre l).filterMap fun b => φ.hom.toFun (some b)
  rw [← fibres l, ← List.map_eq_flatMap, List.filterMap_map]
  conv_lhs => rw [← List.filterMap_some (l := rival.fibre l)]
  exact List.filterMap_congr fun k _ => (hpt k).symm

/-- In particular each `ρⁱ` of `Assoc^⊗` is strongly coCartesian over `Fin∗`. -/
theorem isStrongCocart_assLeg
    (m : ℕ) (k : Fin m) :
    IsStrongCocart Ass.toFinPointed
      (show assObj m ⟶ assObj 1 from
        assLeg m k) :=
  isStrongCocart_inertLift _ _ _

/-- The maps `ρⁱ` exhibit `⟨n⟩` as a product in `Assoc^⊗` relative to `Fin∗`. -/
theorem assRelProd {n y : ℕ}
    (θ : FinPointed.of y ⟶ FinPointed.of n)
    (leg : Fin n → Ass.Hom y 1)
    (hleg : ∀ k, (leg k).toFinPointed =
      θ ≫ FinPointed.proj n k) :
    ∃! f : Ass.Hom y n,
      f.toFinPointed = θ ∧ ∀ k,
        (show assObj y ⟶ assObj 1 from
          (show assObj y ⟶ assObj n from f) ≫
            (show assObj n ⟶ assObj 1 from
              assLeg n k)) = leg k := by
  let joint : Ass.Hom y n :=
    { toFinPointed := θ
      fibre k := (leg k).fibre 0
      nodup k := (leg k).nodup 0
      mem_fibre b k := by
        rw [(leg k).mem_fibre, hleg]
        change
          (θ.hom.toFun (some b)).bind _ =
            _ ↔ _
        cases θ.hom.toFun (some b) with
        | none => simp
        | some q => by_cases hq : q = k <;> simp [hq] }
  refine ⟨joint, ⟨rfl, fun k => Ass.Hom.ext (by exact (hleg k).symm) (funext fun q => ?_)⟩, ?_⟩
  · rw [Subsingleton.elim q 0]
    exact List.flatMap_singleton _ _
  · rintro rival ⟨hbase, hcomp⟩
    refine Ass.Hom.ext hbase (funext fun k => ?_)
    have atZero := congrArg (fun χ : Ass.Hom y 1 => χ.fibre 0) (hcomp k)
    exact (List.flatMap_singleton _ _).symm.trans atZero

end AssModel

section Monoidal

/-- The nerve of the identity, viewed as `q : C^⊗ = N(∫ const PUnit) ≅ N(Assoc^⊗) ⟶ N(Assoc^⊗)`. -/
abbrev assQ :
    nerve Assoc ⟶ assNerve.{0} :=
  up (nerve Assoc)

theorem assQ_comp :
    assQ ≫ assProj.{0} =
      nerveMap Ass.toFinPointed ≫
        up (nerve FinPointed) :=
  rfl

theorem assQ_mk₁ {m c : ℕ}
    (f : assObj m ⟶ assObj c) :
    (assQ ≫ assProj.{0}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f :
          (nerve Assoc) _⦋1⦌) =
      finStarEdge f.toFinPointed :=
  congrArg ULift.up <|
    ComposableArrows.ext₁ rfl rfl <| by
      simp
      rfl

/-- For an identity map, all edges are coCartesian. -/
theorem isCocartesianEdge_id
    {X : SSet.{0}} (γ : X _⦋1⦌) :
    IsCocartesianEdge (𝟙 X) γ := by
  intro _ _ bot _ sq
  exact ⟨⟨{ l := bot, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- As `q` is an isomorphism, all edges of `N(Assoc^⊗)` are `q`-coCartesian. -/
theorem isCocartesianEdge_assQ
    (γ : (nerve Assoc) _⦋1⦌) :
    IsCocartesianEdge assQ γ := by
  have viaId := isCocartesianEdge_comp_up (𝟙 (nerve Assoc)) γ (isCocartesianEdge_id γ)
  rw [Category.id_comp] at viaId
  exact viaId

/-- A coCartesian edge of `X` gives a coCartesian edge of `ULift X` under `X ≅ ULift X`. -/
theorem isCocartesianEdge_of_up
    {X Y : SSet.{0}}
    (π : uliftFunctor.{0}.obj X ⟶ Y)
    (γ : X _⦋1⦌)
    (hγ : IsCocartesianEdge (up X ≫ π) γ) :
    IsCocartesianEdge π
      ((up X).app _ γ) := by
  intro n top bot htop sq
  obtain ⟨⟨sol⟩⟩ := hγ n (top ≫ down X) bot (by
    change (down X).app _ (top.app _ _) = γ
    rw [htop]; rfl)
    ⟨by rw [Category.assoc, ← Category.assoc (down X), down_up, Category.id_comp]; exact sq.w⟩
  exact CommSq.HasLift.mk' (CommSq.LiftStruct.mk (sol.l ≫ up X)
    (by rw [← Category.assoc, sol.fac_left, Category.assoc, down_up, Category.comp_id])
    (by rw [Category.assoc]; exact sol.fac_right))

/-- The projection `N(Assoc^⊗) → N(Fin∗)` makes `N(Assoc^⊗)` an ∞-operad (HA 4.1.1.3). -/
theorem isInfinityOperad_assQ :
    IsInfinityOperad
      (assQ ≫ assProj.{0}) := by
  rw [assQ_comp]
  refine ⟨innerFibrations_nerveMap _,
    ?_, ?_, ?_⟩
  -- inert maps have coCartesian lifts
  · intro v w hw hv
    obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective v
    obtain ⟨w⟩ := w
    obtain ⟨p, q, θ, rfl⟩ := ComposableArrows.mk₁_surjective w
    have hpx : p = x := congrArg (fun t : finPointedNerve.{0} _⦋0⦌ => t.down.obj 0) hv
    subst hpx
    obtain ⟨pt, hpt⟩ := exists_inert_section θ hw
    exact
      ⟨ComposableArrows.mk₁
          (show assObj p ⟶ assObj q from
            inertLift θ pt hpt),
        ComposableArrows.ext₀ rfl,
        assQ_mk₁ _,
        isCocartesianEdge_comp_up _ _ <|
          isCocartesianEdge_nerveMap _ _ <|
            isStrongCocart_inertLift θ pt hpt⟩
  -- an edge over `ρⁱ` has to be the standard one, and those form a relative product
  · intro m v legs hv hlegs
    obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective v
    have hxm : x = m := congrArg (fun t : finPointedNerve.{0} _⦋0⦌ => t.down.obj 0) hv
    subst hxm
    have standard : legs = fun k =>
        ComposableArrows.mk₁ (show assObj x ⟶ assObj 1 from assLeg x k) := by
      funext k
      obtain ⟨hstart, hbase, -⟩ := hlegs k
      obtain ⟨p, q, θ, hθ⟩ :=
        ComposableArrows.mk₁_surjective (legs k)
      rw [hθ] at hstart hbase ⊢
      have hpx : p = x := congrArg (fun t : ComposableArrows Assoc 0 => t.obj 0) hstart
      subst hpx
      obtain rfl : q = assObj 1 :=
        congrArg (fun t : finPointedNerve.{0} _⦋1⦌ => t.down.obj 1) hbase
      replace hbase := (assQ_mk₁ θ).symm.trans hbase
      have hρ : θ.toFinPointed = FinPointed.proj p k :=
        arrow_eq (congrArg (fun t : finPointedNerve.{0} _⦋1⦌ => Arrow.mk t.down.hom) hbase)
      congr 1
      refine Ass.Hom.ext hρ (funext fun j => ?_)
      have sameMem : ∀ r,
          r ∈ θ.fibre j ↔ r ∈ [k] := by
        intro r
        rw [θ.mem_fibre, hρ, Subsingleton.elim j 0]
        exact
          ((assLeg p k).mem_fibre r 0).symm
      have perm := (List.perm_ext_iff_of_nodup
        (θ.nodup j) (List.nodup_singleton k)).2 sameMem
      exact List.perm_singleton.1 perm
    rw [standard]
    exact isDiscreteRelativeLimit_nerve _ _ fun _ θ fs hfs => assRelProd θ fs hfs
  -- a tuple of objects over `⟨1⟩` is the family of entries of an object over `⟨m⟩`
  · intro m c hc
    refine
      ⟨ComposableArrows.mk₀ <| assObj m,
        fun j => ComposableArrows.mk₁ (show assObj m ⟶ assObj 1 from assLeg m j), rfl,
        fun j => ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀
          (congrArg (fun t : finPointedNerve.{0} _⦋0⦌ => t.down.obj 0) (hc j)).symm,
          assQ_mk₁ _,
          isCocartesianEdge_comp_up _ _ <|
            isCocartesianEdge_nerveMap _ _ <|
              isStrongCocart_assLeg m j⟩⟩

/-- The isomorphism `q : N(Assoc^⊗) ≅ N(Assoc^⊗)` is a coCartesian fibration. -/
theorem isCocartesianFibration_assQ :
    IsCocartesianFibration
      assQ := by
  have hinner := innerFibrations_nerveMap (𝟭 Assoc)
  refine ⟨?_, fun _ γ hγ => ⟨γ.down, congrArg ULift.down hγ, rfl, isCocartesianEdge_assQ _⟩⟩
  exact hinner

/-- The map `N(Assoc^⊗) ⟶ N(Assoc^⊗)` is a monoidal ∞-category, namely the one of the discrete
monoidal category on a point, since `∫ const PUnit ≅ Assoc^⊗`. -/
theorem isMonoidal_assQ :
    IsMonoidalInfinityCategory
      assQ :=
  ⟨isCocartesianFibration_assQ, isInfinityOperad_assQ, fun _ hγ =>
    ⟨hγ.1, isCocartesianEdge_of_up _ _ hγ.2⟩⟩

end Monoidal

section Underlying

/-- The `k`-simplex of `N(Assoc^⊗)` that is constant with value `x`. -/
abbrev constS (x : Assoc)
    (k : SimplexCategoryᵒᵖ) :
    (nerve Assoc).obj k :=
  (Functor.const _).obj x

/-- The map `S ⟶ N(Assoc^⊗)` that is constant with value `x`. -/
def objMap (S : SSet.{0})
    (x : Assoc) :
    S ⟶ nerve Assoc where
  app l :=
    TypeCat.ofHom fun _ => constS x l
  naturality _ _ _ := rfl

theorem comp_objMap
    {A B : SSet.{0}}
    (u : A ⟶ B) (x : Assoc) :
    u ≫ objMap B x =
      objMap A x :=
  rfl

/-- The map from `S` to the fibre `C = C^⊗_⟨1⟩`; the simplices of this fibre are just the constant
ones at `⟨1⟩`. -/
def fibLift (S : SSet.{0}) :
    S ⟶ monoidalUnderlying assQ :=
  pullback.lift
    (objMap S (assObj 1))
    (stdSimplex.isTerminalObj₀.from _)
    (by
      ext l y
      rfl)

/-- Maps that agree after composing with `up` are equal. -/
theorem up_cancel'
    {X Y : SSet.{0}} {f g : X ⟶ Y}
    (agree : f ≫ up Y = g ≫ up Y) :
    f = g := by
  have lowered := congrArg (· ≫ down Y) agree
  simpa only [Category.assoc, up_down, Category.comp_id] using lowered

/-- The underlying ∞-category `C = C^⊗_⟨1⟩` is a point. -/
def isTerminal_fib :
    IsTerminal
      (monoidalUnderlying assQ) :=
  IsTerminal.ofUniqueHom fibLift fun S w => by
    apply pullback.hom_ext
    · apply up_cancel'
      change w ≫ pullback.fst _ _ ≫ assQ = fibLift S ≫ pullback.fst _ _ ≫ assQ
      rw [pullback.condition,
        ← Category.assoc,
        ← Category.assoc]
      congr 1
      exact IsTerminal.hom_ext
        stdSimplex.isTerminalObj₀ _ _
    · exact IsTerminal.hom_ext
        stdSimplex.isTerminalObj₀ _ _

theorem monoidalι_assQ :
    monoidalι assQ =
      objMap _ (assObj 1) := by
  rw [← Category.id_comp (monoidalι assQ),
    isTerminal_fib.hom_ext
      (𝟙 _) (fibLift _)]
  exact pullback.lift_fst _ _ _

/-- Restricting `snd ≫ g` along `lift (𝟙, const t)` gives the constant map at the vertex `t` of the
edge `g`. -/
theorem const_edge
    {A : SSet.{0}} {a b : Assoc}
    (g : a ⟶ b) (t : Fin 2) :
    lift (𝟙 A)
        (const (stdSimplex.obj₀Equiv.symm t)) ≫
      snd A Δ[1] ≫
        yonedaEquiv.symm
          (ComposableArrows.mk₁ g) =
      objMap A
        ((ComposableArrows.mk₁ g).obj t) := by
  ext l y
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
  exact
    (ComposableArrows.mk₁ g).map_id t

/-- A morphism `f : ⟨m⟩ ⟶ ⟨1⟩` of `Assoc^⊗` transports the constant map at `⟨m⟩` to the constant
map at `⟨1⟩`. -/
theorem transport
    {A : SSet.{0}} {m : ℕ}
    (f : Ass.Hom m 1) :
    IsCocartesianTransportOver assQ
      (assEdge f)
      (objMap A (assObj m))
      (objMap A (assObj 1))
      (snd A Δ[1] ≫
        SSet.yonedaEquiv.symm
          (ComposableArrows.mk₁
            (X₀ := assObj m)
            (X₁ := assObj 1) f)) := by
  refine ⟨const_edge _ 0,
    const_edge _ 1, ?_,
    fun _ => isCocartesianEdge_assQ _⟩
  rw [Category.assoc]
  congr 1

/-- The pairing map, constant at `⟨2⟩`. -/
abbrev ptPair :
    monoidalUnderlying assQ ⊗
        monoidalUnderlying assQ ⟶
      nerve Assoc :=
  objMap _ (assObj 2)

/-- Unit and tensor product for the monoidal ∞-category `N(Assoc^⊗) ⟶ N(Assoc^⊗)`, that is, for the
discrete monoidal category on a point. The unit is where `[] : ⟨0⟩ ⟶ ⟨1⟩` ends, the pair of `x` and
`y` is `⟨2⟩`, and `x ⊗ y` is the point; the three transports lie over the orderings `[0]`, `[1]`
and `[0, 1]`. -/
def ptMonoidalTensorUnit :
    MonoidalTensorUnit assQ where
  unit :=
    (fibLift Δ[0]).app _
      (stdSimplex.obj₀Equiv.symm 0)
  unit_transport :=
    ⟨ComposableArrows.mk₁
        (show assObj 0 ⟶ assObj 1 from
          Ass.ofOrdering (m := 0) []
            List.nodup_nil),
      ULift.ext _ _
        (ComposableArrows.ext₀ rfl),
      (by
        rw [monoidalι_assQ]
        exact ComposableArrows.ext₀ rfl),
      rfl,
      isCocartesianEdge_assQ _⟩
  pair := ptPair
  tensor := fibLift _
  transport_fst := ⟨_, by
    rw [monoidalι_assQ, comp_objMap]
    exact transport _⟩
  transport_snd := ⟨_, by
    rw [monoidalι_assQ, comp_objMap]
    exact transport _⟩
  transport_tensor := ⟨_, by
    rw [monoidalι_assQ, comp_objMap]
    exact transport _⟩

end Underlying

end Associative.PtUnderlying
end Quasicategory.Algebra
end HT.Witnesses.AlgebraicTopology

open CategoryTheory
open Limits Opposite SSet
open MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed SimplicialCategory

namespace HT.Witnesses.AlgebraicTopology
namespace Quasicategory.Algebra
namespace Associative.BoolAss

open Algebra.Associative in
attribute [local instance]
  BoolModel.boolMonoidal
  BoolModel.boolSymmetric
  BoolModel.boolWeakEquivalences
  BoolModel.boolCofibrations
  BoolModel.boolFibrations
  BoolModel.boolModelCategory
  BoolModel.boolMonoidalModel

open Simplicial
open BoolModel BoolModel.Model
open BoolModel.NerveTools BoolModel.ThinTools
open PtUnderlying

/-- Objects of `Bool^⊗` over `Assoc^⊗`: pairs `(⟨n⟩, (c₁, …, cₙ))`. -/
structure AObj where
  /-- The number `n` of entries. -/
  n : ℕ
  /-- The entries `c₁, …, cₙ`. -/
  c : Fin n → Bool

/-- The same tuple, regarded as an object of `Bool^{×,Fin∗}`. -/
abbrev AObj.toObj
    (t : AObj) : Obj :=
  ⟨t.n, t.c⟩

instance : Category AObj where
  Hom s t :=
    {θ : Ass.Hom s.n t.n //
      Good s.toObj t.toObj θ.toFinPointed}
  id t := ⟨𝟙 (show Assoc from t.n), fun k hk => hk k rfl⟩
  comp u v := ⟨CategoryStruct.comp (obj := Assoc) u.1 v.1, fun q hq => v.2 q fun k hk => u.2 k
    fun b hb => hq b (by
      show v.1.toFinPointed.hom.toFun (ap u.1.toFinPointed b) = some q
      rw [hb]
      exact hk)⟩
  id_comp u :=
    Subtype.ext <|
      Category.id_comp (obj := Assoc) u.1
  comp_id u :=
    Subtype.ext <|
      Category.comp_id (obj := Assoc) u.1
  assoc u v w :=
    Subtype.ext <|
      Category.assoc (obj := Assoc) u.1 v.1 w.1

/-- The functor `Bool^⊗ ⥤ Assoc^⊗` that forgets the tuple. -/
def PA : AObj ⥤ Assoc where
  obj t := show Assoc from t.n
  map u := u.1

/-- The functor `Bool^⊗ ⥤ Bool^{×,Fin∗}` that forgets the orderings of the fibres. -/
def Φ : AObj ⥤ Obj where
  obj t := t.toObj
  map u := ⟨u.1.toFinPointed, u.2⟩

/-- The conjunction functor `(cᵢ) ↦ ⋀ cᵢ` on `Bool^⊗`. -/
def PrA :
    AObj ⥤ Bool :=
  Φ ⋙ Pr

/-- The projection `Bool^⊗ ⥤ Fin∗`, through `Assoc^⊗`. -/
abbrev PF :
    AObj ⥤ FinPointed :=
  PA ⋙ Ass.toFinPointed

/-- The map `q : Bool^⊗ ⟶ N(Assoc^⊗)` of simplicial sets. -/
abbrev qA :
    nerve AObj ⟶ assNerve.{0} :=
  nerveMap PA ≫
    up (nerve Assoc)

/-- The map `Bool^⊗ ⟶ N(Fin∗)` of simplicial sets. -/
abbrev projA :
    nerve AObj ⟶ finPointedNerve.{0} :=
  nerveMap PF ≫
    up (nerve FinPointed)

theorem qA_comp :
    qA ≫ assProj.{0} =
      projA :=
  rfl

/-- A morphism of `Bool^⊗`, regarded as an edge of the nerve. -/
abbrev edgeA {x y : AObj}
    (u : x ⟶ y) :
    (nerve AObj) _⦋1⦌ :=
  ComposableArrows.mk₁ u

theorem qA_edge
    {s t : AObj} (u : s ⟶ t) :
    qA.app _ (edgeA u) =
      ULift.up
        (ComposableArrows.mk₁ (PA.map u)) :=
  congrArg ULift.up <|
    ca1_ext' rfl

theorem projA_edge
    {s t : AObj} (u : s ⟶ t) :
    projA.app _ (edgeA u) =
      ULift.up
        (ComposableArrows.mk₁ (PF.map u)) :=
  congrArg ULift.up <|
    ComposableArrows.ext₁ rfl rfl <| by
      simp
      rfl

/-- Strongly coCartesian morphisms compose along functors: when `φ` is one for `F` and `F.map φ`
is one for `G`, then `φ` is one for `F ⋙ G`. -/
theorem isStrongCocart_comp
    {A B K : Type}
    [Category.{0} A] [Category.{0} B]
    [Category.{0} K]
    (F : A ⥤ B) (G : B ⥤ K)
    {a b : A} (φ : a ⟶ b)
    (hF : IsStrongCocart F φ)
    (hG : IsStrongCocart G (F.map φ)) :
    IsStrongCocart (F ⋙ G) φ := by
  intro c ψ θ hθ
  obtain ⟨m₁, ⟨fac₁, over₁⟩, uniq₁⟩ := hG (F.map ψ) θ hθ
  obtain ⟨m₂, ⟨fac₂, over₂⟩, uniq₂⟩ := hF ψ m₁ fac₁
  refine ⟨m₂, ⟨fac₂, ?_⟩, ?_⟩
  · exact Eq.trans (congrArg G.map over₂) over₁
  · rintro m' ⟨fac', over'⟩
    have image : F.map φ ≫ F.map m' = F.map ψ :=
      (F.map_comp φ m').symm.trans (congrArg F.map fac')
    exact uniq₂ m' ⟨fac', uniq₁ (F.map m') ⟨image, over'⟩⟩

/-- A morphism of `Bool^⊗` is strongly coCartesian over `Assoc^⊗` if its target lies below the
transport of its source. -/
theorem isStrongCocart_of_leA
    {s t : AObj} (u : s ⟶ t)
    (below : ∀ q, t.c q = true →
      ∀ k, ap u.1.toFinPointed k = some q →
        s.c k = true) :
    IsStrongCocart PA u := by
  intro r v θ hθ
  have base :
      u.1.toFinPointed ≫ θ.toFinPointed =
        v.1.toFinPointed :=
    congrArg Ass.Hom.toFinPointed hθ
  refine
    ⟨⟨θ, fun q hq => v.2 q fun k hk => ?_⟩,
      ⟨Subtype.ext hθ, rfl⟩,
      fun w hw => Subtype.ext hw.2⟩
  have through :
      v.1.toFinPointed.hom.toFun (some k) =
        θ.toFinPointed.hom.toFun
          (ap u.1.toFinPointed k) := by
    rw [← base]
    rfl
  have hits := through.symm.trans hk
  cases hval : ap u.1.toFinPointed k with
  | none =>
    rw [hval] at hits
    have missing : (none : Option (Fin r.n)) = some q :=
      θ.toFinPointed.hom.map_point.symm.trans hits
    exact absurd missing.symm (Option.some_ne_none q)
  | some p =>
    rw [hval] at hits
    exact below p (hq p hits) k hval

/-- The coCartesian transport `θ_! s` of the object `s` along `θ`. -/
def pushObjA
    (s : AObj) {m : ℕ}
    (θ : Ass.Hom s.n m) : AObj :=
  ⟨m, fun q => decide
    (∀ k, ap θ.toFinPointed k = some q →
      s.c k = true)⟩

/-- The coCartesian morphism `s ⟶ θ_! s` over `θ`. -/
def pushA
    (s : AObj) {m : ℕ}
    (θ : Ass.Hom s.n m) :
    s ⟶ pushObjA s θ :=
  ⟨θ, fun _ all => decide_eq_true all⟩

theorem isStrongCocart_pushA
    (s : AObj) {m : ℕ}
    (θ : Ass.Hom s.n m) :
    IsStrongCocart PA (pushA s θ) := by
  refine isStrongCocart_of_leA _ fun q hq k hk => ?_
  simp only [decide_eq_true_eq, pushObjA] at hq
  exact hq k hk

/-- Over an inert map, `Assoc^⊗` has no other map than the inert lift. -/
theorem eq_inertLift
    {k l : ℕ} (θ : Ass.Hom k l)
    (sec : Fin l → Fin k)
    (hsec : ∀ p q,
      θ.toFinPointed.hom.toFun (some p) = some q ↔
        p = sec q) :
    θ =
      inertLift θ.toFinPointed sec hsec := by
  refine Ass.Hom.ext rfl <| funext fun q => ?_
  have sameMem : ∀ p,
      p ∈ θ.fibre q ↔ p ∈ [sec q] := by
    intro p
    rw [θ.mem_fibre, List.mem_singleton]
    exact hsec p q
  have perm : (θ.fibre q).Perm [sec q] :=
    (List.perm_ext_iff_of_nodup
      (θ.nodup q) (List.nodup_singleton _)).2 sameMem
  exact List.perm_singleton.1 perm

/-- A map of `Assoc^⊗` that becomes inert in `Fin∗` is strongly coCartesian over `Fin∗`. -/
theorem isStrongCocart_of_inert
    {k l : ℕ} (θ : Ass.Hom k l)
    (inertθ : FinPointed.inert θ.toFinPointed) :
    IsStrongCocart Ass.toFinPointed
      (show assObj k ⟶ assObj l from θ) := by
  obtain ⟨r, hr⟩ := exists_inert_section _ inertθ
  rw [eq_inertLift θ r hr]
  exact isStrongCocart_inertLift _ r hr

theorem cocartesianLiftA
    (v : (nerve AObj) _⦋0⦌)
    (γ : assNerve.{0} _⦋1⦌)
    (start :
      (assNerve.{0} : SSet.{0}).δ 1 γ =
        qA.app _ v) :
    ∃ γ' : (nerve AObj) _⦋1⦌,
      (nerve AObj).δ 1 γ' = v ∧
        qA.app _ γ' = γ ∧
          IsCocartesianEdge qA γ' := by
  obtain ⟨s, rfl⟩ := ComposableArrows.mk₀_surjective v
  rcases γ with ⟨γ⟩
  obtain ⟨k, l, θ, rfl⟩ := ComposableArrows.mk₁_surjective γ
  obtain rfl : k = PA.obj s :=
    congrArg (fun w : assNerve.{0} _⦋0⦌ => w.down.obj 0) start
  refine
    ⟨edgeA (pushA s (m := l) θ),
      ComposableArrows.ext₀ rfl, qA_edge _, ?_⟩
  exact isCocartesianEdge_comp_up _ _ <|
    isCocartesianEdge_nerveMap _ _ <|
      isStrongCocart_pushA s θ

theorem isCocartesianFibration_qA :
    IsCocartesianFibration
      qA := by
  refine ⟨innerFibrations_nerveMap _, fun v γ hγ => ?_⟩
  exact cocartesianLiftA v γ hγ

theorem pr_push_leA
    {s t : AObj} (u : s ⟶ t) :
    PrA.obj (pushObjA s u.1) ≤
      PrA.obj t := by
  obtain ⟨w, -⟩ :=
    isStrongCocart_pushA s u.1 u (𝟙 _) (Category.comp_id _)
  exact leOfHom (PrA.map w)

/-- If the edge `u` is coCartesian, then `⋀` takes the same value on its target as on the transport
of its source. -/
theorem pr_targetA
    {s t : AObj} (u : s ⟶ t)
    (cocart :
      IsCocartesianEdge projA (edgeA u)) :
    PrA.obj t =
      PrA.obj (pushObjA s u.1) := by
  refine (le_antisymm (pr_push_leA u) ?_).symm
  let can := pushA s u.1
  -- `u` and `can` start at the same vertex, so they span a horn
  have sameStart :
      stdSimplex.δ 1 ≫ yonedaEquiv.symm (edgeA u) =
        stdSimplex.δ 1 ≫ yonedaEquiv.symm (edgeA can) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm,
      stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ <|
      ComposableArrows.ext₀ rfl
  let corner :
      (Λ[2, 0] : SSet.{0}) ⟶ nerve AObj :=
    horn₂₀.isPushout.desc _ _ sameStart
  -- in the base, a triangle whose last edge is an identity fills it
  let base :
      Δ[2] ⟶ finPointedNerve.{0} :=
    yonedaEquiv.symm
      (ULift.up
        (ComposableArrows.mk₂ (PF.map u) (𝟙 (PF.obj t))))
  have face : ∀ i,
      stdSimplex.δ i ≫ base =
        SSet.yonedaEquiv.symm
          ((finPointedNerve.{0}).δ i
            (ULift.up
              (ComposableArrows.mk₂ (PF.map u) (𝟙 (PF.obj t))))) := by
    intro i
    exact stdSimplex.δ_comp_yonedaEquiv_symm _ _
  have edge01 :
      corner.app _
          (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) =
        edgeA u := by
    rw [horn_edge_eq,
      ← comp_app_apply horn₂₀.ι₀₁ corner,
      horn₂₀.isPushout.inl_desc,
      yonedaEquiv_symm_app_id]
  have square :
      CommSq corner Λ[2, 0].ι projA base := by
    refine ⟨?_⟩
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc,
        horn.ι_ι_assoc, face,
        yonedaEquiv_symm_comp', projA_edge]
      exact congrArg
        (fun e : ComposableArrows FinPointed 1 =>
          SSet.yonedaEquiv.symm (fpSimplex e)) (nerve.δ₂_mk₂_eq _ _).symm
    · rw [horn₂₀.isPushout.inr_desc_assoc,
        horn.ι_ι_assoc, face,
        yonedaEquiv_symm_comp', projA_edge]
      refine congrArg
        (fun e : ComposableArrows FinPointed 1 =>
          SSet.yonedaEquiv.symm (fpSimplex e)) ((nerve.δ₁_mk₂_eq _ _).trans ?_).symm
      rw [Category.comp_id]
      rfl
  obtain ⟨⟨filler⟩⟩ := cocart 0 corner base edge01 square
  let chain : ComposableArrows AObj 2 :=
    SSet.yonedaEquiv filler.l
  have hchain :
      filler.l = SSet.yonedaEquiv.symm chain :=
    (Equiv.symm_apply_apply _ _).symm
  have side01 :
      stdSimplex.δ 2 ≫ filler.l =
        SSet.yonedaEquiv.symm (edgeA u) := by
    rw [← horn.ι_ι 0 2 (by decide),
      Category.assoc, filler.fac_left]
    exact horn₂₀.isPushout.inl_desc _ _ sameStart
  have side02 :
      stdSimplex.δ 1 ≫ filler.l =
        SSet.yonedaEquiv.symm (edgeA can) := by
    rw [← horn.ι_ι 0 1 (by decide),
      Category.assoc, filler.fac_left]
    exact horn₂₀.isPushout.inr_desc _ _ sameStart
  rw [hchain,
    stdSimplex.δ_comp_yonedaEquiv_symm] at side01 side02
  -- the last edge of the lifted triangle gives the inequality
  have end01 := congrArg
    (fun e : ComposableArrows AObj 1 => PrA.obj (e.obj 1))
    (SSet.yonedaEquiv.symm.injective side01)
  have end02 := congrArg
    (fun e : ComposableArrows AObj 1 => PrA.obj (e.obj 1))
    (SSet.yonedaEquiv.symm.injective side02)
  calc
    PrA.obj t = PrA.obj (chain.obj 1) := end01.symm
    _ ≤ PrA.obj (chain.obj 2) :=
      leOfHom (PrA.map (chain.map' 1 2))
    _ = PrA.obj (pushObjA s u.1) := end02

/-- Objects over `⟨1⟩` with the same product are equal. -/
theorem obj_one_extA
    {s t : AObj}
    (ones : s.n = 1) (onet : t.n = 1)
    (samePr : PrA.obj s = PrA.obj t) :
    s = t := by
  have sameObj : s.toObj = t.toObj :=
    obj_one_ext ones onet samePr
  obtain ⟨k, a⟩ := s
  obtain ⟨l, b⟩ := t
  cases sameObj
  rfl

/-- Two edges of `N(Bool^⊗)` are equal as soon as their endpoints and their images in `Assoc^⊗`
agree. -/
theorem ca1_extA
    {α β : ComposableArrows AObj 1}
    (sources : α.obj 0 = β.obj 0)
    (targets : α.obj 1 = β.obj 1)
    (images :
      Arrow.mk (PA.map α.hom) =
        Arrow.mk (PA.map β.hom)) :
    α = β := by
  obtain ⟨s, t, u, rfl⟩ := ComposableArrows.mk₁_surjective α
  obtain ⟨s', t', v, rfl⟩ := ComposableArrows.mk₁_surjective β
  obtain rfl : s = s' := sources
  obtain rfl : t = t' := targets
  have over : PA.map u = PA.map v := arrow_eq images
  have same : u = v := Subtype.ext over
  rw [same]

/-- The morphisms `ρⁱ : s ⟶ sᵢ` make `s` a product relative to `Fin∗`. -/
theorem relProdA (s : AObj) :
    IsRelProd PF
      (fun k : Fin s.n =>
        pushA s (assLeg s.n k)) := by
  intro r θ g hg
  have legs : ∀ k,
      (g k).1.toFinPointed =
        θ ≫ FinPointed.proj s.n k := hg
  obtain ⟨w, ⟨over, parts⟩, uniq⟩ :=
    assRelProd θ (fun k => (g k).1) legs
  have good :
      Good r.toObj s.toObj w.toFinPointed := fun q hq => by
    rw [over] at hq
    have atLeg := (g q).2 ⟨0, Nat.one_pos⟩ (fun k hk =>
      hq k (proj_comp_ap θ q k
        ((congrArg (fun χ => ap χ k) (legs q)).symm.trans hk)))
    simp only [decide_eq_true_eq, pushObjA] at atLeg
    refine atLeg q ?_
    have leg :
        ap (assLeg s.n q).toFinPointed q =
          ap (FinPointed.proj s.n q) q := rfl
    rw [leg, proj_ap, if_pos rfl]
    rfl
  refine
    ⟨⟨w, good⟩,
      ⟨over, fun k => Subtype.ext (parts k)⟩, ?_⟩
  rintro w' ⟨over', parts'⟩
  have same := uniq w'.1
    ⟨over', fun k => congrArg Subtype.val (parts' k)⟩
  exact Subtype.ext same

theorem isInfinityOperad_projA :
    IsInfinityOperad
      (qA ≫ assProj.{0}) := by
  rw [qA_comp]
  refine
    ⟨innerFibrations_nerveMap _,
      ?_, ?_, ?_⟩
  -- inert edges have coCartesian lifts
  · intro v γ inertγ start
    obtain ⟨s, rfl⟩ := ComposableArrows.mk₀_surjective v
    rcases γ with ⟨γ⟩
    obtain ⟨k, l, θ, rfl⟩ := ComposableArrows.mk₁_surjective γ
    obtain rfl : k = PF.obj s :=
      congrArg (fun w : finPointedNerve.{0} _⦋0⦌ => w.down.obj 0) start
    obtain ⟨r, hr⟩ := exists_inert_section θ inertγ
    refine
      ⟨edgeA (pushA s (m := l) (inertLift θ r hr)),
        ComposableArrows.ext₀ rfl, projA_edge _, ?_⟩
    exact isCocartesianEdge_comp_up _ _ <|
      isCocartesianEdge_nerveMap _ _ <|
        isStrongCocart_comp PA Ass.toFinPointed _
          (isStrongCocart_pushA _ _)
          (isStrongCocart_inertLift θ r hr)
  -- a family of coCartesian legs over the `ρⁱ` is a relative limit
  · intro m v legs hv hlegs
    obtain ⟨s, rfl⟩ := ComposableArrows.mk₀_surjective v
    have size : s.n = m :=
      congrArg (fun w : finPointedNerve.{0} _⦋0⦌ => w.down.obj 0) hv
    subst size
    have standard :
        legs = fun k => edgeA (pushA s (assLeg s.n k)) := by
      refine funext fun k => ?_
      obtain ⟨start, over, cocart⟩ := hlegs k
      obtain ⟨a, b, u, hu⟩ :=
        ComposableArrows.mk₁_surjective (legs k)
      rw [hu] at start over cocart ⊢
      have sameStart : a = s :=
        congrArg (fun w : ComposableArrows AObj 0 => w.obj 0) start
      subst sameStart
      have over' := (projA_edge u).symm.trans over
      have baseArrow :
          Arrow.mk (PF.map u) =
            Arrow.mk (FinPointed.proj a.n k) :=
        congrArg
          (fun w : finPointedNerve.{0} _⦋1⦌ => Arrow.mk w.down.hom) over'
      have single : b.n = 1 :=
        congrArg
          (fun w : finPointedNerve.{0} _⦋1⦌ => w.down.obj 1) over
      have target :
          b = pushObjA a (assLeg a.n k) := by
        refine obj_one_extA single rfl ?_
        rw [pr_targetA u cocart]
        exact
          (pr_push_proj a.toObj (PF.map u) k baseArrow).trans
            (pr_push_proj a.toObj _ k rfl).symm
      subst target
      have sameMap :
          u.1.toFinPointed = FinPointed.proj a.n k :=
        arrow_eq baseArrow
      refine ca1_extA rfl rfl <|
        congrArg Arrow.mk ?_
      refine Ass.Hom.ext sameMap <|
        funext fun (j : Fin 1) => ?_
      have sameMem : ∀ r,
          r ∈ u.1.fibre j ↔ r ∈ [k] := by
        intro r
        refine (u.1.mem_fibre r j).trans ?_
        rw [sameMap, Subsingleton.elim j 0]
        exact
          ((assLeg a.n k).mem_fibre r 0).symm
      have perm := (List.perm_ext_iff_of_nodup
        (u.1.nodup j) (List.nodup_singleton k)).2 sameMem
      exact List.perm_singleton.1 perm
    rw [standard]
    exact isDiscreteRelativeLimit_nerve PF _ <|
      relProdA s
  -- objects over `⟨1⟩` can be glued to an object over `⟨m⟩`
  · intro m d hd
    let glued : AObj :=
      ⟨m, fun k => PrA.obj ((d k).obj 0)⟩
    refine
      ⟨ComposableArrows.mk₀ glued,
        fun k => edgeA (pushA glued (assLeg m k)), rfl,
        fun k => ⟨ComposableArrows.ext₀ rfl,
          ComposableArrows.ext₀ ?_, projA_edge _,
          isCocartesianEdge_comp_up _ _ <|
            isCocartesianEdge_nerveMap _ _ <|
              isStrongCocart_comp PA Ass.toFinPointed _
                (isStrongCocart_pushA _ _)
                (isStrongCocart_assLeg m k)⟩⟩
    have single : ((d k).obj 0).n = 1 :=
      congrArg
        (fun w : finPointedNerve.{0} _⦋0⦌ => w.down.obj 0) (hd k)
    refine obj_one_extA rfl single ?_
    change
      Pr.obj (pushObj glued.toObj (FinPointed.proj m k)) = _
    rw [pr_push_proj glued.toObj _ k rfl,
      Obj.val, dif_pos k.isLt]

theorem isMonoidal_qA :
    IsMonoidalInfinityCategory
      qA := by
  refine
    ⟨isCocartesianFibration_qA,
      isInfinityOperad_projA,
      fun γ hγ => ⟨hγ.1, ?_⟩⟩
  obtain ⟨s, t, u, rfl⟩ := ComposableArrows.mk₁_surjective γ
  have inertu : FinPointed.inert u.1.toFinPointed := hγ.1
  have upstairs :
      IsCocartesianEdge
        (up (nerve Assoc) ≫ assProj.{0})
        (ComposableArrows.mk₁ (PA.map u) :
          (nerve Assoc) _⦋1⦌) := by
    rw [← assQ, assQ_comp]
    exact isCocartesianEdge_comp_up _ _ <|
      isCocartesianEdge_nerveMap _ _ <|
        isStrongCocart_of_inert u.1 inertu
  rw [qA_edge]
  exact isCocartesianEdge_of_up _ _ upstairs

/-- The underlying ∞-category of `qA`, which is its fibre `C = C^⊗_⟨1⟩`. -/
abbrev FibA :
    SSet.{0} :=
  monoidalUnderlying qA

/-- The functor `Boolᵏ ⥤ Bool^⊗` that includes the fibre over `⟨k⟩`. -/
def inclN (k : ℕ) :
    Tup k ⥤ AObj where
  obj a := ⟨k, a⟩
  map {a b} u :=
    ⟨𝟙 (show Assoc from k), fun q hq => by
      have below := (show ∀ p, a p ≤ b p from leOfHom u) q
      rw [Bool.le_iff_imp] at below
      exact below (hq q rfl)⟩
  map_id _ := rfl
  map_comp _ _ :=
    Subtype.ext
      (Category.id_comp (obj := Assoc) _).symm

theorem assNerve_hom_ext
    {S : SSet.{0}}
    (φ ψ : S ⟶ assNerve.{0})
    (agree :
      φ ≫ down (nerve Assoc) =
        ψ ≫ down _) :
    φ = ψ := by
  have raised := congrArg (· ≫ up (nerve Assoc)) agree
  simpa only [Category.assoc, down_up, Category.comp_id] using raised

/-- The map `N(Bool¹) ⟶ C` that compares the two. -/
def tupToFibA :
    nerve (Tup 1) ⟶ FibA :=
  pullback.lift
    (nerveMap (inclN 1))
    (stdSimplex.isTerminalObj₀.from _)
    (assNerve_hom_ext _ _ <|
      nerve_hom_ext fun _ => rfl)

/-- The map `C ⟶ N(Bool¹)` back, which takes `x` to the 1-tuple `(⋀ xᵢ)`. -/
def fibToTupA :
    FibA ⟶ nerve (Tup 1) :=
  pullback.fst _ _ ≫
    nerveMap (PrA ⋙ constFun)

theorem tupToFibA_fst :
    tupToFibA ≫ pullback.fst _ _ =
      nerveMap (inclN 1) :=
  pullback.lift_fst _ _ _

theorem pr_inclN_one
    (v : Bool) :
    PrA.obj
        ((inclN 1).obj (fun _ => v)) =
      v := by
  cases v <;> rfl

theorem inclN_pr :
    inclN 1 ⋙ PrA ⋙ constFun =
      𝟭 (Tup 1) := by
  refine CategoryTheory.Functor.ext
    (fun a => funext fun k => ?_)
    fun _ _ _ => Subsingleton.elim _ _
  fin_cases k
  change PrA.obj ((inclN 1).obj a) = a 0
  have isConst : a = fun _ => a 0 :=
    funext fun r => by
      fin_cases r
      rfl
  rw [isConst]
  exact pr_inclN_one _

theorem tupToFibA_fibToTupA :
    tupToFibA ≫ fibToTupA =
      𝟙 _ := by
  have through :
      tupToFibA ≫ fibToTupA =
        nerveMap (inclN 1 ⋙ PrA ⋙ constFun) := by
    unfold fibToTupA
    rw [← Category.assoc, tupToFibA_fst]
    rfl
  rw [through, inclN_pr]
  rfl

theorem fibA_n
    (γ : FibA _⦋1⦌) (k : Fin 2) :
    (((pullback.fst _ _ : FibA ⟶ nerve AObj).app _ γ).obj k).n = 1 :=
  have square := pullback_cond_app qA (const (assVertex 1)) γ
  congrArg (fun w : assNerve.{0} _⦋1⦌ => w.down.obj k) square

theorem fibA_edge
    (γ : FibA _⦋1⦌) :
    Arrow.mk
        (PA.map
          ((pullback.fst _ _ : FibA ⟶ nerve AObj).app _ γ).hom) =
      Arrow.mk (𝟙 (assObj 1)) := by
  have square := pullback_cond_app qA (const (assVertex 1)) γ
  refine (congrArg
    (fun w : assNerve.{0} _⦋1⦌ => Arrow.mk w.down.hom) square).trans ?_
  rfl

theorem inclN_pr_obj (Y : AObj) (hY : Y.n = 1) :
    (inclN 1).obj (constFun.obj (PrA.obj Y)) = Y := by
  refine obj_one_extA rfl hY ?_
  exact pr_inclN_one _

theorem fibToTupA_fst : fibToTupA ≫ nerveMap (inclN 1) = pullback.fst _ _ := by
  refine nerve_hom_ext fun x => ?_
  exact ca1_extA (inclN_pr_obj _ (fibA_n x 0)) (inclN_pr_obj _ (fibA_n x 1))
    (Eq.trans rfl (fibA_edge x).symm)

instance : IsIso tupToFibA := by
  refine ⟨⟨fibToTupA, tupToFibA_fibToTupA,
    pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
  rw [Category.assoc, tupToFibA_fst, Category.id_comp]
  exact fibToTupA_fst

end BoolAss

namespace BoolAss

open
  HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative in
attribute [local instance]
  BoolModel.boolMonoidal BoolModel.boolSymmetric
  BoolModel.boolWeakEquivalences BoolModel.boolCofibrations
  BoolModel.boolFibrations
  BoolModel.boolModelCategory BoolModel.boolMonoidalModel

open BoolModel BoolModel.Model
open BoolModel.NerveTools BoolModel.ThinTools
open PtUnderlying

/-- Data for a square of transports in `Bool^⊗`: two monotone families of tuples over a preorder
`Idx`, joined by a fixed map `α : ⟨n⟩ ⟶ ⟨m⟩` of `Assoc^⊗`. -/
structure TrDataA
    (Idx : Type) [Preorder Idx] where
  /-- Length of the tuples at the source. -/
  n : ℕ
  /-- Length of the tuples at the target. -/
  m : ℕ
  /-- The underlying morphism in `Assoc^⊗`. -/
  α : Ass.Hom n m
  /-- The family of tuples at the source. -/
  s : Idx → Tup n
  /-- The family of tuples at the target. -/
  t : Idx → Tup m
  s_mono : Monotone s
  t_mono : Monotone t
  good : ∀ x y : Idx, x ≤ y →
    Good ⟨n, s x⟩ ⟨m, t y⟩
      α.toFinPointed

variable {Idx : Type} [Preorder Idx]
variable (tr : TrDataA Idx)

/-- Object part of the transport square: source tuples at `0`, target tuples at `1`. -/
def gObjA : GIdx Idx → AObj
  | Prod.mk a ⟨0, _⟩ => ⟨tr.n, tr.s a⟩
  | Prod.mk a ⟨_ + 1, _⟩ => ⟨tr.m, tr.t a⟩

/-- Morphism part of the transport square: `α` across, identities of `Assoc^⊗` along `Idx`. -/
def gHomA :
    ∀ x y : GIdx Idx, x ≤ y →
      (gObjA tr x ⟶ gObjA tr y)
  | Prod.mk _ ⟨0, _⟩, Prod.mk _ ⟨0, _⟩, hle => (inclN tr.n).map (homOfLE (tr.s_mono hle.1))
  | Prod.mk a ⟨0, _⟩, Prod.mk b ⟨_ + 1, _⟩, hle => ⟨tr.α, tr.good a b hle.1⟩
  | Prod.mk _ ⟨_ + 1, _⟩, Prod.mk _ ⟨0, _⟩, hle =>
    absurd (Fin.le_def.1 hle.2) (Nat.not_succ_le_zero _)
  | Prod.mk _ ⟨_ + 1, _⟩, Prod.mk _ ⟨_ + 1, _⟩, hle =>
    (inclN tr.m).map (homOfLE (tr.t_mono hle.1))

/-- The functor `Idx × [1] ⥤ Bool^⊗` assembled from `gObjA` and `gHomA`. -/
def gFunA : GIdx Idx ⥤ AObj where
  obj := gObjA tr
  map u := gHomA tr _ _ (leOfHom u)
  map_id p := by
    rcases p with ⟨a, ⟨_ | _, _⟩⟩ <;> rfl
  map_comp {p q r} u v := by
    rcases p with ⟨a, ⟨_ | _, _⟩⟩ <;> rcases q with ⟨b, ⟨_ | _, _⟩⟩ <;>
      rcases r with ⟨c, ⟨_ | _, _⟩⟩
    all_goals first
      | exact absurd (Fin.le_def.1 (leOfHom u).2) (Nat.not_succ_le_zero _)
      | exact absurd (Fin.le_def.1 (leOfHom v).2) (Nat.not_succ_le_zero _)
      | exact Subtype.ext <|
          (Category.id_comp (obj := Assoc) _).symm
      | exact Subtype.ext <|
          (Category.comp_id (obj := Assoc) _).symm

end BoolAss

namespace BoolAss

open
  HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative in
attribute [local instance]
  BoolModel.boolMonoidal BoolModel.boolSymmetric
  BoolModel.boolWeakEquivalences BoolModel.boolCofibrations
  BoolModel.boolFibrations
  BoolModel.boolModelCategory BoolModel.boolMonoidalModel

open Simplicial
open BoolModel BoolModel.Model
open BoolModel.NerveTools BoolModel.ThinTools
open PtUnderlying

variable {Idx : Type} [Preorder Idx]
variable (tr : TrDataA Idx)

/-- Pulling a transport square back along `χ : S ⟶ N(Idx)` gives a homotopy
`S × Δ[1] ⟶ Bool^⊗`. -/
def gTransportA {S : SSet.{0}}
    (χ : S ⟶ nerve Idx) :
    S ⊗ Δ[1] ⟶ nerve AObj :=
  (thinNerve (GIdx Idx)).lift
      (fun w => nerveEquiv.symm (gVertex χ w)) (g_mono χ) ≫
    nerveMap (gFunA tr)

theorem gTransportA_end
    {S : SSet.{0}} (χ : S ⟶ nerve Idx)
    (b : Fin 2) :
    lift (𝟙 S)
          (const (stdSimplex.obj₀Equiv.symm b)) ≫
        gTransportA tr χ =
      χ ≫
        nerveMap (gι b ⋙ gFunA tr) := by
  have atEnd :
      lift (𝟙 S) (const (stdSimplex.obj₀Equiv.symm b)) ≫
        (thinNerve (GIdx Idx)).lift
          (fun w => nerveEquiv.symm (gVertex χ w)) (g_mono χ) =
      χ ≫ nerveMap (gι b) := by
    refine (thinNerve (GIdx Idx)).sep _ _ fun v => ?_
    apply nerveEquiv.injective
    have hv := (thinNerve (GIdx Idx)).lift_app
      (fun w => nerveEquiv.symm (gVertex χ w)) (g_mono χ)
      ((lift (𝟙 S) (const (stdSimplex.obj₀Equiv.symm b))).app _ v)
    rw [comp_app_apply, hv, Equiv.apply_symm_apply, comp_app_apply]
    change (nerveEquiv (χ.app _ v), stdSimplex.obj₀Equiv ((const _).app _ v)) =
      (gι b).obj (nerveEquiv (χ.app _ v))
    rw [const_app_zero,
      Equiv.apply_symm_apply]
    rfl
  rw [gTransportA, ← Category.assoc, atEnd, Category.assoc]
  rfl

theorem gFunA_PA_arrow
    (x y : GIdx Idx) (hxy : x ≤ y) :
    Arrow.mk
        (PA.map ((gFunA tr).map (homOfLE hxy))) =
      Arrow.mk
        ((ComposableArrows.mk₁
          (X₀ := show Assoc from tr.n)
          (X₁ := show Assoc from tr.m)
          tr.α).map (homOfLE hxy.2)) := by
  have hid : ∀ (k : Fin 2) (hk : k ≤ k), homOfLE hk = 𝟙 k := fun _ _ => rfl
  obtain ⟨a, k⟩ := x
  obtain ⟨b, k'⟩ := y
  fin_cases k <;> fin_cases k'
  · exact congrArg Arrow.mk (by rw [hid, CategoryTheory.Functor.map_id]; rfl)
  · rfl
  · exact absurd (Fin.le_def.1 hxy.2) <|
      Nat.not_succ_le_zero _
  · exact congrArg Arrow.mk (by rw [hid, CategoryTheory.Functor.map_id]; rfl)

theorem gTransportA_proj
    {S : SSet.{0}} (χ : S ⟶ nerve Idx) :
    gTransportA tr χ ≫ qA =
      snd _ _ ≫
        SSet.yonedaEquiv.symm (assEdge tr.α) := by
  refine assNerve_hom_ext _ _ (nerve_hom_ext fun γ => ca1_ext' ?_)
  have rel := (thinNerve_R_iff _ _).1 (g_mono χ γ)
  exact gFunA_PA_arrow tr _ _ rel

theorem gTransportA_cocartesian
    {S : SSet.{0}} (χ : S ⟶ nerve Idx)
    (cocart : ∀ j : Idx, IsStrongCocart PA
      ((gFunA tr).map (homOfLE (show
        ((j, 0) : GIdx Idx) ≤ (j, 1) from
          ⟨le_rfl, Fin.zero_le _⟩))))
    (v : S _⦋0⦌) :
    IsCocartesianEdge qA
      (SSet.yonedaEquiv
        (lift (const v) (𝟙 Δ[1]) ≫ gTransportA tr χ)) := by
  have ends (k : Fin 2) :
      gVertex χ (vtx (SSet.yonedaEquiv (lift (const v) (𝟙 Δ[1]))) k) =
        (nerveEquiv (χ.app _ v), k) := by
    rw [vtx_yonedaEquiv]
    exact Prod.ext (congrArg (fun w : S _⦋0⦌ => nerveEquiv (χ.app _ w))
      (const_app_zero (S := Δ[1]) v (stdSimplex.obj₀Equiv.symm k)))
      (stdSimplex.obj₀Equiv.{0}.apply_symm_apply k)
  have asEdge :
      SSet.yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ gTransportA tr χ) =
        edgeA ((gFunA tr).map
          (homOfLE (show
            ((nerveEquiv (χ.app _ v), 0) : GIdx Idx) ≤
              (nerveEquiv (χ.app _ v), 1) from
            ⟨le_rfl, Fin.zero_le _⟩))) := by
    rw [SSet.yonedaEquiv_comp]
    refine ca1_extA ?_ ?_ ?_
    · have source := congrArg (gObjA tr) (ends 0)
      exact source
    · have target := congrArg (gObjA tr) (ends 1)
      exact target
    · exact
        (gFunA_PA_arrow tr _ _
          ((thinNerve_R_iff _ _).1 (g_mono χ _))).trans rfl
  rw [asEdge]
  exact isCocartesianEdge_comp_up _ _ <|
    isCocartesianEdge_nerveMap _ _ <| cocart _

open HomotopicalAlgebra

/-- On vertices, a pair `(x, y)` of objects of `C` goes to the pair of meets `(⋀ x, ⋀ y)`. -/
def pairVertexA
    (w : (FibA ⊗ FibA) _⦋0⦌) : TT :=
  (nerveEquiv (fibToTupA.app _ w.1),
    nerveEquiv (fibToTupA.app _ w.2))

theorem fibA_mono
    (γ : (FibA ⊗ FibA) _⦋1⦌) :
    (thinNerve TT).R
      (nerveEquiv.symm <| pairVertexA <| vtx γ 0)
      (nerveEquiv.symm <| pairVertexA <| vtx γ 1) := by
  rw [thinNerve_R_iff]
  refine ⟨?_, ?_⟩
  · exact (thinNerve (Tup 1)).rel_app fibToTupA γ.1
  · exact (thinNerve (Tup 1)).rel_app fibToTupA γ.2

/-- The map `C × C ⟶ N(Bool¹ × Bool¹)` determined by `pairVertexA`. -/
def ψA : FibA ⊗ FibA ⟶ nerve TT :=
  (thinNerve TT).lift (fun w => nerveEquiv.symm (pairVertexA w)) fibA_mono

theorem ψA_fst : ψA ≫ nerveMap fstFun = fst _ _ ≫ fibToTupA := by
  refine (thinNerve (Tup 1)).sep _ _ fun w => ?_
  apply nerveEquiv.injective
  rw [comp_app_apply, ψA]
  erw [(thinNerve TT).lift_app]
  rfl

theorem ψA_snd : ψA ≫ nerveMap sndFun = snd _ _ ≫ fibToTupA := by
  refine (thinNerve (Tup 1)).sep _ _ fun w => ?_
  apply nerveEquiv.injective
  rw [comp_app_apply, ψA]
  erw [(thinNerve TT).lift_app]
  rfl

theorem ap_ofOrdering {k : ℕ}
    (xs : List (Fin k)) (nodup : xs.Nodup)
    (x : Fin k) :
    ap (Ass.ofOrdering xs nodup).toFinPointed x =
      if x ∈ xs then some 0 else none :=
  rfl

/-- Transport to the first factor, over the ordering `[0] : ⟨2⟩ ⟶ ⟨1⟩`. -/
def e₀ : TrDataA TT where
  n := 2
  m := 1
  α :=
    Ass.ofOrdering (m := 2) [0] <| List.nodup_singleton _
  s := sPair
  t q := q.1
  s_mono := sPair_mono
  t_mono _ _ hle := hle.1
  good a b hle k hk := by
    have htrue := hk 0 (by fin_cases k; rw [ap_ofOrdering]; simp)
    fin_cases k
    exact bool_true_of_le (hle.1 0) htrue

/-- Transport to the second factor, over the ordering `[1] : ⟨2⟩ ⟶ ⟨1⟩`. -/
def e₁ : TrDataA TT where
  n := 2
  m := 1
  α :=
    Ass.ofOrdering (m := 2) [1] <| List.nodup_singleton _
  s := sPair
  t q := q.2
  s_mono := sPair_mono
  t_mono _ _ hle := hle.2
  good a b hle k hk := by
    have htrue := hk 1 (by fin_cases k; rw [ap_ofOrdering]; simp)
    fin_cases k
    exact bool_true_of_le (hle.2 0) htrue

/-- Transport to the meet of both factors, over the ordering `[0, 1] : ⟨2⟩ ⟶ ⟨1⟩`. -/
def e₂ : TrDataA TT where
  n := 2
  m := 1
  α :=
    Ass.ofOrdering (m := 2) [0, 1] <| by decide
  s := sPair
  t q := fun _ => q.1 0 && q.2 0
  s_mono := sPair_mono
  t_mono _ _ hle _ := and_mono (hle.1 0) (hle.2 0)
  good a b hle k hk := by
    have hfst := hk 0 (by fin_cases k; rw [ap_ofOrdering]; simp)
    have hsnd := hk 1 (by fin_cases k; rw [ap_ofOrdering]; simp)
    change (b.1 0 && b.2 0) = true
    rw [bool_true_of_le (hle.1 0) hfst, bool_true_of_le (hle.2 0) hsnd]
    rfl

theorem cocartA₀ (q : TT) :
    IsStrongCocart PA
      ((gFunA e₀).map (homOfLE (show
        ((q, 0) : GIdx TT) ≤ (q, 1) from
          ⟨le_rfl, Fin.zero_le _⟩))) :=
  isStrongCocart_of_leA _ fun k hk r hr => by
    fin_cases k
    fin_cases r
    · exact hk
    · have missed :
          ap (Ass.ofOrdering (m := 2) [0]
            (List.nodup_singleton _)).toFinPointed 1 = some 0 := hr
      rw [ap_ofOrdering] at missed
      simp at missed

theorem cocartA₁ (q : TT) :
    IsStrongCocart PA
      ((gFunA e₁).map (homOfLE (show
        ((q, 0) : GIdx TT) ≤ (q, 1) from
          ⟨le_rfl, Fin.zero_le _⟩))) :=
  isStrongCocart_of_leA _ fun k hk r hr => by
    fin_cases k
    fin_cases r
    · have missed :
          ap (Ass.ofOrdering (m := 2) [1]
            (List.nodup_singleton _)).toFinPointed 0 = some 0 := hr
      rw [ap_ofOrdering] at missed
      simp at missed
    · exact hk

theorem cocartA₂ (q : TT) :
    IsStrongCocart PA
      ((gFunA e₂).map (homOfLE (show
        ((q, 0) : GIdx TT) ≤ (q, 1) from
          ⟨le_rfl, Fin.zero_le _⟩))) :=
  isStrongCocart_of_leA _ fun k hk r _ => by
    have both : (q.1 0 && q.2 0) = true := hk
    rw [Bool.and_eq_true] at both
    obtain ⟨hfst, hsnd⟩ := both
    fin_cases r
    · exact hfst
    · exact hsnd

/-- The vertex `⊤` of `C`, which serves as the unit. -/
def unitVA :
    FibA _⦋0⦌ :=
  tupToFibA.app (op ⦋0⦌) <| tv true

/-- The morphism from the empty tuple to `(⊤)` lying over the empty ordering
`[] : ⟨0⟩ ⟶ ⟨1⟩`; it is coCartesian. -/
def unitHomA :
    (⟨0, Fin.elim0⟩ : AObj) ⟶
      ⟨1, fun _ => true⟩ :=
  ⟨Ass.ofOrdering (m := 0) []
      List.nodup_nil,
    fun _ _ => rfl⟩

/-- A choice of unit and tensor product for `Bool^⊗ ⟶ N(Assoc^⊗)`. The edge `() ⟶ (⊤)` over `[]`
exhibits `⊤` as the unit. The pairing sends `a`, `b` to the tuple `(a, b)` over `⟨2⟩`, whose
coCartesian transports over `[0]`, `[1]` and `[0, 1]` are `a`, `b` and `a ∧ b`. -/
def boolAssTensorUnit :
    MonoidalTensorUnit qA where
  unit := unitVA
  unit_transport :=
    ⟨edgeA unitHomA,
      ULift.ext _ _ (ComposableArrows.ext₀ rfl),
      by
        change _ =
          (pullback.fst qA
            (const (X := Δ[0]) (assVertex 1))).app (op ⦋0⦌)
              (tupToFibA.app (op ⦋0⦌) (tv true))
        rw [← comp_app_apply,
          tupToFibA_fst]
        exact ComposableArrows.ext₀ rfl,
      qA_edge _,
      isCocartesianEdge_comp_up _ _ <|
        isCocartesianEdge_nerveMap _ _ <|
          isStrongCocart_of_leA _ fun _ _ r => r.elim0⟩
  pair :=
    ψA ≫
      nerveMap (gι 0 ⋙ gFunA e₀)
  tensor :=
    ψA ≫
      nerveMap tensFun ≫ tupToFibA
  transport_fst :=
    ⟨gTransportA e₀ ψA,
      gTransportA_end e₀ ψA 0,
      by
        rw [gTransportA_end]
        change ψA ≫ nerveMap fstFun ≫
          nerveMap (inclN 1) = _
        rw [← Category.assoc, ψA_fst,
          Category.assoc, fibToTupA_fst],
      gTransportA_proj e₀ ψA,
      gTransportA_cocartesian e₀ ψA cocartA₀⟩
  transport_snd :=
    ⟨gTransportA e₁ ψA,
      gTransportA_end e₁ ψA 0,
      by
        rw [gTransportA_end]
        change ψA ≫ nerveMap sndFun ≫
          nerveMap (inclN 1) = _
        rw [← Category.assoc, ψA_snd,
          Category.assoc, fibToTupA_fst],
      gTransportA_proj e₁ ψA,
      gTransportA_cocartesian e₁ ψA cocartA₁⟩
  transport_tensor :=
    ⟨gTransportA e₂ ψA,
      gTransportA_end e₂ ψA 0,
      by
        rw [gTransportA_end]
        change ψA ≫ nerveMap tensFun ≫
          nerveMap (inclN 1) = _
        rw [Category.assoc,
          Category.assoc, tupToFibA_fst],
      gTransportA_proj e₂ ψA,
      gTransportA_cocartesian e₂ ψA cocartA₂⟩

/-- The comparison map `loc : N(Bool^c) ⟶ C`; it is invertible. -/
def locA :
    nerve BoolC ⟶ FibA :=
  nerveMap locFun ≫ tupToFibA

instance : IsIso locA := by
  change IsIso (nerveMap locFun ≫ tupToFibA)
  infer_instance

theorem fibToTupA_loc
    (b : BoolC) :
    fibToTupA.app (op ⦋0⦌)
        (locA.app (op ⦋0⦌) (cv b)) =
      tv b.obj := by
  have back : locA ≫ fibToTupA = nerveMap locFun := by
    rw [locA, Category.assoc,
      tupToFibA_fibToTupA, Category.comp_id]
  change (locA ≫ fibToTupA).app (op ⦋0⦌) (cv b) = _
  rw [back]
  rfl

theorem locA_vertex
    (b : BoolC) :
    locA.app (op ⦋0⦌) (cv b) =
      tupToFibA.app (op ⦋0⦌) (tv b.obj) := by
  rw [locA, comp_app_apply]
  refine congrArg (tupToFibA.app _) ?_
  exact ComposableArrows.ext₀ rfl

theorem isLocalizationAt_locA :
    IsLocalizationAt
      (fun γ : (nerve BoolC) _⦋1⦌ =>
        weakEquivalences Bool
          ((ObjectProperty.ι _).map γ.hom))
      locA := by
  have inv_of_we : ∀ a : (nerve BoolC) _⦋1⦌,
      weakEquivalences Bool ((ObjectProperty.ι _).map a.hom) →
        (nerve BoolC).IsInvertibleEdge a := by
    intro a ha
    have : IsIso ((ObjectProperty.ι _).map a.hom) := ha
    have hom_iso : IsIso a.hom := isIso_of_reflects_iso _ (ObjectProperty.ι _)
    exact isInvertibleEdge_nerve a hom_iso
  refine ⟨fun a ha => isInvertibleEdge_map (inv_of_we a ha) _, fun E _ => ?_⟩
  have pre_iso : IsIso ((MonoidalClosed.pre locA).app E) := by
    refine ⟨⟨(MonoidalClosed.pre (inv locA)).app E, ?_, ?_⟩⟩
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id,
        MonoidalClosed.pre_id]
      rfl
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id,
        MonoidalClosed.pre_id]
      rfl
  have ho_equiv :
      (hoFunctor.map
        ((MonoidalClosed.pre locA).app E)).toFunctor.IsEquivalence :=
    (Cat.equivOfIso
      (hoFunctor.mapIso (asIso ((MonoidalClosed.pre locA).app E)))).isEquivalence_functor
  refine ⟨inferInstance, inferInstance, fun G => ⟨fun _ a ha =>
    isInvertibleEdge_map (inv_of_we a ha) _, fun _ => ?_⟩⟩
  refine Functor.EssSurj.mem_essImage _ _

theorem tensorA_vertex (p q : BoolC) :
    boolAssTensorUnit.tensor.app (op ⦋0⦌)
        ((locA.app (op ⦋0⦌) (cv p),
          locA.app (op ⦋0⦌) (cv q)) :
            (FibA ⊗ FibA) _⦋0⦌) =
      tupToFibA.app (op ⦋0⦌)
        (tv (p.obj && q.obj)) := by
  have on_vertex (w : (FibA ⊗ FibA) _⦋0⦌) :
      ψA.app (op ⦋0⦌) w =
        nerveEquiv.symm (pairVertexA w) :=
    (thinNerve TT).lift_app _ fibA_mono w
  have ψ_val :=
    on_vertex
      ((locA.app (op ⦋0⦌) (cv p),
        locA.app (op ⦋0⦌) (cv q)) :
          (FibA ⊗ FibA) _⦋0⦌)
  change
    tupToFibA.app _
        ((nerveMap tensFun).app _ (ψA.app _ _)) = _
  congr 1
  rw [ψ_val]
  apply ComposableArrows.ext₀
  change
    tensFun.obj
      ((nerveEquiv
          (fibToTupA.app (op ⦋0⦌) (locA.app (op ⦋0⦌) (cv p))),
        nerveEquiv
          (fibToTupA.app (op ⦋0⦌) (locA.app (op ⦋0⦌) (cv q)))) : TT) = _
  rw [fibToTupA_loc, fibToTupA_loc]
  rfl

end BoolAss
end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative

open CategoryTheory Limits Opposite
open SSet MonoidalCategory
open CartesianMonoidalCategory MonoidalClosed
open HomotopicalAlgebra

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative
namespace BoolAss

open
  HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative in
attribute [local instance]
  BoolModel.boolMonoidal
  BoolModel.boolSymmetric
  BoolModel.boolWeakEquivalences
  BoolModel.boolCofibrations
  BoolModel.boolFibrations
  BoolModel.boolModelCategory
  BoolModel.boolMonoidalModel

open Simplicial BoolModel
open BoolModel.Model BoolModel.NerveTools
open BoolModel.ThinTools PtUnderlying

theorem constFun_evalFun : constFun ⋙ evalFun = 𝟭 Bool := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro _ _ _
  exact Subsingleton.elim _ _

theorem evalFun_constFun : evalFun ⋙ constFun = 𝟭 (Tup 1) := by
  have on_obj : ∀ c : Tup 1, (evalFun ⋙ constFun).obj c = (𝟭 (Tup 1)).obj c :=
    fun c => funext fun i => by fin_cases i; rfl
  exact CategoryTheory.Functor.ext on_obj fun _ _ _ => Subsingleton.elim _ _

instance : IsIso (nerveMap constFun) := by
  refine ⟨⟨nerveMap evalFun, ?_, ?_⟩⟩
  · change nerveMap (constFun ⋙ evalFun) = _
    rw [constFun_evalFun]
    rfl
  · change nerveMap (evalFun ⋙ constFun) = _
    rw [evalFun_constFun]
    rfl

/-- The isomorphism `N(Bool) ⟶ C` that serves as the localization map on all of `Bool`. -/
def locB : nerve Bool ⟶ FibA :=
  nerveMap constFun ≫ tupToFibA

instance : IsIso locB := by
  rw [locB]
  infer_instance

instance : IsIso fibToTupA := by
  have inv_eq : inv tupToFibA = fibToTupA := IsIso.inv_eq_of_hom_inv_id tupToFibA_fibToTupA
  rw [← inv_eq]
  infer_instance

theorem locB_fibToTupA :
    locB ≫ fibToTupA =
      nerveMap constFun := by
  change (nerveMap constFun ≫ tupToFibA) ≫ fibToTupA = _
  rw [Category.assoc, tupToFibA_fibToTupA, Category.comp_id]

theorem locB_vertex (b : Bool) :
    locB.app (op ⦋0⦌)
        (ComposableArrows.mk₀ b) =
      tupToFibA.app (op ⦋0⦌) (tv b) :=
  congrArg (tupToFibA.app _) <|
    ComposableArrows.ext₀ rfl

theorem isLocalizationAt_locB :
    IsLocalizationAt
      (fun γ : (nerve Bool) _⦋1⦌ =>
        weakEquivalences Bool γ.hom)
      locB := by
  have inv_of_we : ∀ a : (nerve Bool) _⦋1⦌, weakEquivalences Bool a.hom →
      (nerve Bool).IsInvertibleEdge a := by
    intro a ha
    have hom_iso : IsIso a.hom := ha
    exact isInvertibleEdge_nerve a hom_iso
  refine ⟨fun a ha => isInvertibleEdge_map (inv_of_we a ha) _, fun E _ => ?_⟩
  have pre_iso : IsIso ((MonoidalClosed.pre locB).app E) := by
    refine ⟨⟨(MonoidalClosed.pre (inv locB)).app E, ?_, ?_⟩⟩
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id,
        MonoidalClosed.pre_id]
      rfl
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id,
        MonoidalClosed.pre_id]
      rfl
  have ho_equiv :
      (hoFunctor.map
        ((MonoidalClosed.pre locB).app E)).toFunctor.IsEquivalence :=
    (Cat.equivOfIso
      (hoFunctor.mapIso (asIso ((MonoidalClosed.pre locB).app E)))).isEquivalence_functor
  refine ⟨inferInstance, inferInstance, fun G => ⟨fun _ a ha =>
    isInvertibleEdge_map (inv_of_we a ha) _, fun _ => ?_⟩⟩
  refine Functor.EssSurj.mem_essImage _ _

theorem tensorB_vertex (a b : Bool) :
    boolAssTensorUnit.tensor.app (op ⦋0⦌)
        ((locB.app (op ⦋0⦌) (ComposableArrows.mk₀ a),
          locB.app (op ⦋0⦌) (ComposableArrows.mk₀ b)) :
            (FibA ⊗ FibA) _⦋0⦌) =
      tupToFibA.app (op ⦋0⦌)
        (tv (a && b)) := by
  rw [locB_vertex, locB_vertex]
  have onCofibrant := tensorA_vertex ⟨a, cofibration_bool _⟩ ⟨b, cofibration_bool _⟩
  rw [locA_vertex, locA_vertex] at onCofibrant
  exact onCofibrant

/-- The object of `Bool^⊗` over `⟨n⟩` whose entries are all `⊤`. -/
abbrev trueObj (k : ℕ) : AObj :=
  ⟨k, fun _ => true⟩

/-- The functor `Assoc^⊗ ⥤ Bool^⊗` taking `⟨n⟩` to the constant tuple `(⊤, …, ⊤)`. -/
def trueSec : Assoc ⥤ AObj where
  obj k := trueObj k
  map φ := ⟨φ, fun _ _ => rfl⟩

/-- The map `N(Assoc^⊗) ⟶ N(Bool^⊗)` induced by `trueSec`; it is a section of `qA`. -/
def secMap :
    assNerve.{0} ⟶ nerve AObj :=
  down (nerve Assoc) ≫
    nerveMap trueSec

theorem secMap_qA :
    secMap ≫ qA = 𝟙 _ :=
  rfl

theorem secMap_edge {m n : ℕ}
    (f : Ass.Hom m n) :
    secMap.app (op ⦋1⦌) (assEdge f) =
      edgeA (trueSec.map f) :=
  nerveMap_app_mk₁
    (x := (show Assoc from m))
    (y := (show Assoc from n))
    trueSec f

/-- The section `secMap`, regarded as a vertex of `Fun_{Assoc^⊗}(Assoc^⊗, C^⊗)`. -/
def trueVertex :
    (relativeFunctorSpace
      (𝟙 assNerve.{0}) qA) _⦋0⦌ :=
  relativeFunctorSpace.vertexOfHom
    secMap secMap_qA

theorem toHom_trueVertex :
    relativeFunctorSpace.toHom trueVertex =
      secMap := by
  rw [relativeFunctorSpace.toHom, homOfVertex, trueVertex, relativeFunctorSpace.vertexOfHom]
  rw [← yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst]
  rw [uncurry_curry, lift_fst_assoc, Category.id_comp]

theorem isCocartesianEdge_trueSec {k l : ℕ}
    (f : Ass.Hom k l) :
    IsCocartesianEdge qA
      (edgeA (trueSec.map f)) :=
  isCocartesianEdge_comp_up _ _ <|
    isCocartesianEdge_nerveMap _ _ <|
      isStrongCocart_of_leA _ fun _ _ _ _ => rfl

theorem trueVertex_mem :
    trueVertex ∈
      (assocAlgebras qA).obj (op ⦋0⦌) := by
  rw [mem_assocAlgebras_iff]
  intro a ha
  rw [toHom_trueVertex]
  obtain ⟨a⟩ := a
  obtain ⟨k, l, φ, rfl⟩ := ComposableArrows.mk₁_surjective a
  have φ_inert : FinPointed.inert (Ass.toFinPointed.map φ) := ha.1
  have image_edge : secMap.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ φ)) =
      edgeA (trueSec.map φ) := secMap_edge (m := k) (n := l) φ
  rw [image_edge]
  refine ⟨φ_inert, ?_⟩
  exact
    isCocartesianEdge_comp_up _ _ <|
      isCocartesianEdge_nerveMap _ _ <|
        isStrongCocart_comp PA Ass.toFinPointed _
          (isStrongCocart_of_leA _ <| fun _ _ _ _ => rfl)
          (isStrongCocart_of_inert (k := k) (l := l) φ φ_inert)

/-- The constant tuples `⟨n⟩ ↦ (⊤, …, ⊤)`, as an associative algebra object of `C`. -/
def trueAlg :
    (assocAlgebras qA : SSet.{0}) _⦋0⦌ :=
  ⟨trueVertex, trueVertex_mem⟩

theorem operation_trueAlg {k : ℕ}
    (perm : Equiv.Perm (Fin k)) :
    assocAlgebraOperation trueAlg perm =
      edgeA
        (trueSec.map
          (Ass.ofOrdering (List.ofFn perm)
            (List.nodup_ofFn.2 perm.injective))) := by
  change
    (relativeFunctorSpace.toHom trueVertex).app
      _ _ = _
  rw [toHom_trueVertex]
  exact secMap_edge _

theorem fibToTupA_forget_trueAlg :
    fibToTupA.app (op ⦋0⦌)
        ((assocAlgebraForget qA).app (op ⦋0⦌) trueAlg) =
      tv true := by
  change
    (nerveMap (PrA ⋙ constFun)).app _
        ((monoidalι qA).app _ _) = _
  rw [assocAlgebraForget_apply]
  change
    (nerveMap (PrA ⋙ constFun)).app _
        ((relativeFunctorSpace.toHom trueVertex).app _
          (assVertex 1)) = _
  rw [toHom_trueVertex]
  exact ComposableArrows.ext₀ rfl

end BoolAss
end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative

