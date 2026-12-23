/-
The factorisations of a morphism from the corolla to a line.
-/
import Canon.Lemmas.InfinityCat.TruthValuesDelta
import Canon.Lemmas.FurtherNotions.CompositeChains.BarFactorisations

/-!
# Factorisations of morphisms from the corolla to a line

A line is the object `([1], …, [1], [2], [1], …, [1])` of `Δⁿ`.  A morphism from the corolla to it
that is not cellular hits the end points of `[2]`.  Its factorisations into an active and a cellular
morphism contain those of the morphism from `[1]` onto the end points of `[2]`, and each of them
receives a universal morphism from one of these.

## Main definitions and results

* `ComparisonTheorems.CompositeAlgebra.lineShape k`: the line in the direction `k`.
* `ComparisonTheorems.CompositeAlgebra.exists_line_of_not_isCellular`: the morphisms that are not
  cellular.
* `ComparisonTheorems.CompositeAlgebra.lineCells`: the factorisations of the end points of `[2]` as
  factorisations of such a morphism; `ComparisonTheorems.CompositeAlgebra.exists_lineCells_hom`: the
  universal morphisms.
-/

universe u

open CategoryTheory Simplicial InfinityCat InfinityCat.DeltaN
open FurtherNotions.CompositeChains

namespace ComparisonTheorems.CompositeAlgebra

/-- The morphism from `[1]` onto the end points of `[2]`. -/
abbrev endsTwo : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ := SimplexCategory.mkOfLe 0 2 (Fin.zero_le _)

section Components

variable {G : SimplexCategory ⥤ SimplexCategory}

/-- A factorisation of the end points, in the direction of the line. -/
theorem exists_axis_component (hG : G = 𝟭 _) (e : ⦋1⦌ = G.obj ⦋1⦌) {m : SimplexCategory}
    {p : ⦋1⦌ ⟶ m} {q : m ⟶ G.obj ⦋2⦌} (hq : IsCellularMap q)
    (h : p ≫ q = eqToHom e ≫ G.map endsTwo) :
    ∃ (c : m ⟶ ⦋2⦌) (ε : G.obj m ⟶ m), IsCellularMap c ∧ p ≫ c = endsTwo ∧
      eqToHom e ≫ G.map p ≫ ε = p ∧ ε ≫ q = G.map c ∧
        ∀ {m' : SimplexCategory} (p' : ⦋1⦌ ⟶ m') (q' : m' ⟶ ⦋2⦌) (f : G.obj m' ⟶ m),
          eqToHom e ≫ G.map p' ≫ f = p → f ≫ q = G.map q' →
            ∃ l : m' ⟶ m, p' ≫ l = p ∧ l ≫ c = q' ∧ G.map l ≫ ε = f := by
  subst hG
  refine ⟨q, 𝟙 _, hq, h.trans (Category.id_comp _), ?_, Category.id_comp _,
    fun p' q' f h₁ h₂ => ⟨f, (Category.id_comp _).symm.trans h₁, h₂, Category.comp_id _⟩⟩
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- A factorisation of the end points, in the other directions. -/
theorem exists_constant_component (hG : G = (Functor.const _).obj ⦋1⦌) (e : ⦋1⦌ = G.obj ⦋1⦌)
    {m a : SimplexCategory} {p : ⦋1⦌ ⟶ m} {q : m ⟶ a} {g : G.obj ⦋2⦌ ⟶ a}
    (h : p ≫ q = eqToHom e ≫ G.map endsTwo ≫ g) (x : SimplexCategory) :
    ∃ ε : G.obj x ⟶ m, (∀ p' : ⦋1⦌ ⟶ x, eqToHom e ≫ G.map p' ≫ ε = p) ∧
      (∀ c : x ⟶ ⦋2⦌, ε ≫ q = G.map c ≫ g) ∧
        ∀ {m' : SimplexCategory} (p' : ⦋1⦌ ⟶ m') (f : G.obj m' ⟶ m),
          eqToHom e ≫ G.map p' ≫ f = p → ∀ l : m' ⟶ x, G.map l ≫ ε = f := by
  subst hG
  refine ⟨p, fun _ => ?_, fun _ => ?_, fun p' f h' _ => ?_⟩
  · exact (Category.id_comp _).trans (Category.id_comp _)
  · exact h.trans (Category.id_comp _)
  · exact (Category.id_comp _).trans (h'.symm.trans
      ((Category.id_comp _).trans (Category.id_comp _)))

end Components

section Maps

variable {a b c : SimplexCategory} {f : a ⟶ b} {g : b ⟶ c}

/-- The composite of maps that keep the ends keeps the ends. -/
theorem isActiveMap_comp (hf : IsActiveMap f) (hg : IsActiveMap g) : IsActiveMap (f ≫ g) :=
  ⟨(congrArg g.toOrderHom hf.1).trans hg.1, (congrArg g.toOrderHom hf.2).trans hg.2⟩

/-- The composite of maps without gaps has no gaps. -/
theorem isCellularMap_comp (hf : IsCellularMap f) (hg : IsCellularMap g) :
    IsCellularMap (f ≫ g) := fun i => by
  have hle : f.toOrderHom i.castSucc ≤ f.toOrderHom i.succ :=
    f.toOrderHom.monotone Fin.castSucc_lt_succ.le
  have h := hf i
  show (g.toOrderHom (f.toOrderHom i.succ) : ℕ) ≤ g.toOrderHom (f.toOrderHom i.castSucc) + 1
  obtain h' | h' := Nat.lt_or_ge (f.toOrderHom i.castSucc) (f.toOrderHom i.succ)
  · have hlt : (f.toOrderHom i.castSucc : ℕ) < b.len :=
      h'.trans_le (Nat.lt_succ_iff.1 (f.toOrderHom i.succ).2)
    have h₁ : f.toOrderHom i.castSucc = Fin.castSucc ⟨_, hlt⟩ := rfl
    have h₂ : f.toOrderHom i.succ = Fin.succ ⟨_, hlt⟩ := Fin.ext (by simp; omega)
    rw [h₁, h₂]
    exact hg _
  · rw [le_antisymm hle h']
    exact Nat.le_succ _

end Maps

variable {n : ℕ} (k : Fin n)

/-- The image of `[1]` under the inclusion of an axis is `[1]` in every direction. -/
theorem one_eq_inclFactor (i : Fin n) : ⦋1⦌ = (inclFactor k i).obj ⦋1⦌ := by
  unfold inclFactor
  split_ifs <;> rfl

/-- The corolla is the image of `[1]` under the inclusion of an axis. -/
theorem corolla_eq : corolla.{u} n = (incl k).obj (corolla 1) :=
  congrArg of (funext fun i => one_eq_inclFactor k i)

/-- The corolla as the image of `[1]` under the inclusion of an axis. -/
def axisCorolla : corolla.{u} n ⟶ (incl k).obj (corolla 1) :=
  fun i => eqToHom (one_eq_inclFactor k i)

/-- The inclusion of an axis is the identity in one direction and constant in the others. -/
theorem inclFactor_cases (i : Fin n) :
    inclFactor k i = 𝟭 _ ∨ inclFactor k i = (Functor.const _).obj ⦋1⦌ := by
  unfold inclFactor
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

/-- The identification of the corollas is active. -/
theorem isActive_axisCorolla : IsActive (axisCorolla.{u} k) := fun i => by
  have key : ∀ {a : SimplexCategory} (h : ⦋1⦌ = a), IsActiveMap (eqToHom h) := by
    rintro _ rfl
    exact ⟨rfl, rfl⟩
  exact key _

/-- The inclusion of an axis keeps active morphisms. -/
theorem isActive_incl_map {X Y : DeltaN.{u} 1} {f : X ⟶ Y} (hf : IsActive f) :
    IsActive ((incl k).map f) := fun i => by
  have h : ∀ G : SimplexCategory ⥤ SimplexCategory, G = 𝟭 _ ∨ G = (Functor.const _).obj ⦋1⦌ →
      IsActiveMap (G.map (f 0)) := by
    rintro _ (rfl | rfl)
    · exact hf 0
    · exact ⟨rfl, rfl⟩
  exact h _ (inclFactor_cases k i)

/-- The inclusion of an axis keeps cellular morphisms. -/
theorem isCellular_incl_map {X Y : DeltaN.{u} 1} {f : X ⟶ Y} (hf : IsCellular f) :
    IsCellular ((incl k).map f) := fun i => by
  have h : ∀ G : SimplexCategory ⥤ SimplexCategory, G = 𝟭 _ ∨ G = (Functor.const _).obj ⦋1⦌ →
      IsCellularMap (G.map (f 0)) := by
    rintro _ (rfl | rfl)
    · exact hf 0
    · exact fun j => le_rfl
  exact h _ (inclFactor_cases k i)

/-- The *line* in the direction `k`: it is `[2]` in this direction and `[1]` in the others. -/
abbrev lineShape (i : Fin n) : SimplexCategory := (inclFactor k i).obj ⦋2⦌

section

variable {k} {I : Fin n → SimplexCategory} {g : of.{u} (lineShape k) ⟶ of I}
  {ξ : corolla.{u} n ⟶ of I}

/-- The factorisations of the morphism onto the end points of `[2]`, as factorisations of a morphism
to a line. -/
def lineCells (hg : IsCellular g) (hξ : axisCorolla k ≫ (incl k).map endPoints ≫ g = ξ) :
    ActCell endPoints.{u} ⥤ ActCell ξ where
  obj a := ⟨⟨(incl k).obj a.mid, axisCorolla k ≫ (incl k).map a.act, (incl k).map a.cell ≫ g⟩,
    fun i => isActiveMap_comp (isActive_axisCorolla k i) (isActive_incl_map k a.2.1 i),
    fun i => isCellularMap_comp (isCellular_incl_map k a.2.2.1 i) (hg i), by
      exact (Category.assoc _ _ _).trans ((congrArg (axisCorolla k ≫ ·)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g)
          (((incl k).map_comp _ _).symm.trans (congrArg (incl k).map a.fac))))).trans hξ)⟩
  map {a b} f := ⟨(incl k).map f.1, (Category.assoc _ _ _).trans (congrArg (axisCorolla k ≫ ·)
      (((incl k).map_comp _ _).symm.trans (congrArg (incl k).map f.2.1))),
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g)
      (((incl k).map_comp _ _).symm.trans (congrArg (incl k).map f.2.2)))⟩
  map_id a := Subtype.ext ((incl k).map_id _)
  map_comp f g := Subtype.ext ((incl k).map_comp _ _)

end

/-- Each factorisation of a morphism to a line receives a universal morphism from a factorisation of
the end points of `[2]`. -/
theorem exists_lineCells_hom {g : of.{u} (lineShape k) ⟶ of (lineShape k)}
    {ξ : corolla.{u} n ⟶ of (lineShape k)} (hg : IsCellular g) (hk : g k = 𝟙 _)
    (hξ : axisCorolla k ≫ (incl k).map endPoints ≫ g = ξ) (b : ActCell ξ) :
    ∃ (a : ActCell endPoints.{u}) (ε : (lineCells hg hξ).obj a ⟶ b),
      ∀ {a' : ActCell endPoints.{u}} (f : (lineCells hg hξ).obj a' ⟶ b),
        ∃ l : a' ⟶ a, (lineCells hg hξ).map l ≫ ε = f := by
  have hb (i : Fin n) : b.act i ≫ b.cell i =
      eqToHom (one_eq_inclFactor k i) ≫ (inclFactor k i).map endsTwo ≫ g i :=
    congrFun (b.fac.trans hξ.symm) i
  have hbk := hb k
  rw [hk] at hbk
  obtain ⟨c, ε, hc, hpc, h₁, h₂, h₃⟩ := exists_axis_component (inclFactor_self k)
    (one_eq_inclFactor k k) (b.2.2.1 k) (hbk.trans (congrArg (_ ≫ ·) (Category.comp_id _)))
  have key (i : Fin n) : ∃ δ : (inclFactor k i).obj (b.mid.shape k) ⟶ b.mid.shape i,
      (eqToHom (one_eq_inclFactor k i) ≫ (inclFactor k i).map (b.act k) ≫ δ = b.act i ∧
        δ ≫ b.cell i = (inclFactor k i).map c ≫ g i) ∧ (i = k → δ ≍ ε) ∧
          (i ≠ k → ∀ {m : SimplexCategory} (p : ⦋1⦌ ⟶ m) (f : (inclFactor k i).obj m ⟶ _),
            eqToHom (one_eq_inclFactor k i) ≫ (inclFactor k i).map p ≫ f = b.act i →
              ∀ l : m ⟶ b.mid.shape k, (inclFactor k i).map l ≫ δ = f) := by
    obtain rfl | hi := eq_or_ne i k
    · exact ⟨ε, ⟨h₁, h₂.trans (by rw [hk]; exact (Category.comp_id _).symm)⟩, fun _ => .rfl,
        fun h => absurd rfl h⟩
    · obtain ⟨δ, h₁, h₂, h₃⟩ := exists_constant_component (inclFactor_of_ne k hi)
        (one_eq_inclFactor k i) (hb i) (b.mid.shape k)
      exact ⟨δ, ⟨h₁ _, h₂ c⟩, fun h => absurd h hi, fun _ => h₃⟩
  choose δ hδ hδk hδi using key
  refine ⟨⟨⟨of fun _ => b.mid.shape k, fun _ => b.act k, fun _ => c⟩, fun _ => b.2.1 k, fun _ => hc,
    funext fun _ => hpc⟩, ⟨δ, funext fun i => ?_, funext fun i => (hδ i).2⟩, fun {a'} f => ?_⟩
  · exact (Category.assoc _ _ _).trans (hδ i).1
  · have hf (i : Fin n) : eqToHom (one_eq_inclFactor k i) ≫ (inclFactor k i).map (a'.act 0) ≫
        f.1 i = b.act i :=
      (Category.assoc _ _ _).symm.trans (congrFun f.2.1 i)
    obtain ⟨l, hl₁, hl₂, hl₃⟩ := h₃ (a'.act 0) (a'.cell 0) (f.1 k) (hf k) (by
      have h := congrFun f.2.2 k
      refine h.trans ?_
      show (inclFactor k k).map (a'.cell 0) ≫ g k = _
      rw [hk]
      exact Category.comp_id _)
    refine ⟨⟨fun i => match i with
      | 0 => l, funext fun i => match i with
      | 0 => hl₁, funext fun i => match i with
      | 0 => hl₂⟩, Subtype.ext (funext fun i => ?_)⟩
    obtain rfl | hi := eq_or_ne i k
    · exact (congrArg (_ ≫ ·) (eq_of_heq (hδk i rfl))).trans hl₃
    · exact hδi i hi _ _ (hf i) l

/-- A map from `[1]` to `[2]` with a gap is the one onto the end points. -/
theorem eq_ends_of_not_isCellularMap {G : SimplexCategory ⥤ SimplexCategory} (hG : G = 𝟭 _)
    (e : ⦋1⦌ = G.obj ⦋1⦌) {f : ⦋1⦌ ⟶ G.obj ⦋2⦌} (hf : ¬ IsCellularMap f) :
    eqToHom e ≫ G.map endsTwo ≫ 𝟙 _ = f := by
  subst hG
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  simp only [IsCellularMap, not_forall, not_le] at hf
  obtain ⟨j, hj⟩ := hf
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  have hj : (f.toOrderHom (0 : Fin 2) : ℕ) + 1 < f.toOrderHom (1 : Fin 2) := hj
  have h₂ : (f.toOrderHom (1 : Fin 2) : ℕ) < 3 := (f.toOrderHom (1 : Fin 2)).2
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
  fin_cases i
  · show 0 = (f.toOrderHom (0 : Fin 2) : ℕ)
    omega
  · show 2 = (f.toOrderHom (1 : Fin 2) : ℕ)
    omega

/-- The maps from `[1]` to `[1]` have no gaps. -/
theorem isCellularMap_of_constant {G : SimplexCategory ⥤ SimplexCategory}
    (hG : G = (Functor.const _).obj ⦋1⦌) (e : ⦋1⦌ = G.obj ⦋1⦌) (f : ⦋1⦌ ⟶ G.obj ⦋2⦌) :
    IsCellularMap f ∧ ∃ g : G.obj ⦋2⦌ ⟶ G.obj ⦋2⦌, IsCellularMap g ∧
      eqToHom e ≫ G.map endsTwo ≫ g = f := by
  subst hG
  have h : ∀ f : ⦋1⦌ ⟶ ⦋1⦌, IsCellularMap f := fun f j =>
    (Nat.lt_succ_iff.1 (f.toOrderHom j.succ).2).trans (Nat.le_add_left _ _)
  exact ⟨h f, f, h f, (Category.id_comp _).trans (Category.id_comp _)⟩

/-- A morphism from the corolla to a line that is not cellular hits the end points of `[2]`. -/
theorem exists_line_of_not_isCellular {ξ : corolla.{u} n ⟶ of (lineShape k)}
    (hξ : ¬ IsCellular ξ) : ∃ g : of.{u} (lineShape k) ⟶ of (lineShape k), IsCellular g ∧
      g k = 𝟙 _ ∧ axisCorolla k ≫ (incl k).map endPoints ≫ g = ξ := by
  have key (i : Fin n) : ∃ g : lineShape k i ⟶ lineShape k i, IsCellularMap g ∧ (i = k → g = 𝟙 _) ∧
      eqToHom (one_eq_inclFactor k i) ≫ (inclFactor k i).map endsTwo ≫ g = ξ i := by
    obtain rfl | hi := eq_or_ne i k
    · refine ⟨𝟙 _, fun _ => ?_, fun _ => rfl, ?_⟩
      · exact le_rfl
      · refine eq_ends_of_not_isCellularMap (inclFactor_self i) _ fun h => hξ fun j => ?_
        obtain rfl | hj := eq_or_ne j i
        · exact h
        · exact (isCellularMap_of_constant (inclFactor_of_ne i hj) (one_eq_inclFactor i j) _).1
    · obtain ⟨g, hg, h⟩ := (isCellularMap_of_constant (inclFactor_of_ne k hi)
        (one_eq_inclFactor k i) (ξ i)).2
      exact ⟨g, hg, fun h => absurd h hi, h⟩
  choose g hg hk h using key
  exact ⟨g, hg, hk k rfl, funext h⟩

end ComparisonTheorems.CompositeAlgebra
