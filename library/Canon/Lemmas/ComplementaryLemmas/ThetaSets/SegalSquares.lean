import Canon.Lemmas.ComplementaryLemmas.ThetaSets.IgnoresIsos

/-!
# The suspended interval satisfies the Segal condition

A cell of the suspension of the interval `J` is a function with two values on the vertices of a
shape.  With the double of the number of a vertex added, it becomes a map to a chain, so a
pushout of shapes can be used.
-/

open CategoryTheory Limits Opposite Simplicial

namespace ComplementaryLemmas.ThetaSets

variable {n : ℕ}

/-- The suspension of the interval. -/
abbrev suspendedIso (n : ℕ) : (Theta (n + 2))ᵒᵖ ⥤ Type := Theta.suspension (freeIso n)

variable (n) in
/-- A map from `J × B` to the suspended interval does not depend on `J`. -/
theorem ignoresIsos_suspendedIso : IgnoresIsos (suspendedIso n) :=
  ignoresIsos_suspension _

/-- The number of the last vertex of the shape that `T` has at the place `j`. -/
abbrev fiberLen (T : Theta (n + 2))
    (j : (SimplexCategory.intervalModBoundary.obj T.toWreath.base).obj.Nonbase) : ℕ :=
  (Theta.toWreath (op (T.toWreath.fiber j))).base.unop.len

/-- The map from a shape to a chain with given values on vertices. -/
def toChain (U : Theta (n + 1)) {m : ℕ} (ψ : U.toWreath.base.unop ⟶ ⦋m⦌) :
    U ⟶ (Theta.horizontal n).obj ⦋m⦌ :=
  Quiver.Hom.op ⟨ψ.op, fun _ _ _ => toPoint n _⟩

theorem toChain_ext {U : Theta (n + 1)} {m : ℕ} {f g : U ⟶ (Theta.horizontal n).obj ⦋m⦌}
    (h : (Theta.toWreathHom f).base = (Theta.toWreathHom g).base) : f = g :=
  Quiver.Hom.unop_inj (Wreath.Hom.ext' h fun _ _ _ _ => toPoint_ext n _ _)

/-- A chain of `m` cells, suspended. -/
abbrev suspendedChain (n m : ℕ) : Theta (n + 2) :=
  (Theta.suspend (n + 1)).obj ((Theta.horizontal n).obj ⦋m⦌)

/-- The cell of the suspended interval that has, on each vertex, the parity of its value. -/
def parity {S : Theta (n + 2)} {m : ℕ} (g : S ⟶ suspendedChain n m) :
    Theta.SuspensionCell (freeIso n) S where
  base := (Theta.toWreathHom g).base
  fiber i k h := Codiscrete.functor fun v => decide (((Theta.toWreathHom
    ((Theta.toWreathHom g).fiber i k h).op).base.unop.toOrderHom v : ℕ) % 2 = 1)

theorem parity_comp {R S : Theta (n + 2)} {m : ℕ} (φ : R ⟶ S) (g : S ⟶ suspendedChain n m) :
    parity (φ ≫ g) = (parity g).restrict φ :=
  Theta.SuspensionCell.ext' rfl fun _ _ _ _ => rfl

/-- The map that `g` gives on the vertices of the shapes at two places. -/
def onVertices {S T : Theta (n + 2)} (g : S ⟶ T)
    (i : (SimplexCategory.intervalModBoundary.obj T.toWreath.base).obj.Nonbase)
    (k : (SimplexCategory.intervalModBoundary.obj S.toWreath.base).obj.Nonbase)
    (h : (SimplexCategory.intervalModBoundary.map (Theta.toWreathHom g).base).hom.toFun i.1 = k.1) :
    Fin (fiberLen S k + 1) →o Fin (fiberLen T i + 1) :=
  (Theta.toWreathHom ((Theta.toWreathHom g).fiber i k h).op).base.unop.toOrderHom

theorem onVertices_comp {R S T : Theta (n + 2)} (φ : R ⟶ S) (g : S ⟶ T) {i j k} (hij : _)
    (hjk : _) (hik) (v : Fin (fiberLen R k + 1)) :
    onVertices (φ ≫ g) i k hik v = onVertices g i j hij (onVertices φ j k hjk v) := by
  rw [onVertices, fiber_comp φ g hij hjk hik]
  rfl

/-- A map `g` to a suspended chain *lifts* the cell `x` of the suspended interval on `S` over a map
`f : S → T`: on a vertex it is the double of the number that `f` gives to the vertex, or one more,
as `x` says. -/
structure IsLift {S T : Theta (n + 2)} {m : ℕ} (f : S ⟶ T) (b : op ⦋1⦌ ⟶ T.toWreath.base)
    (x : Theta.SuspensionCell (freeIso n) S) (g : S ⟶ suspendedChain n m) : Prop where
  base_eq : x.base = b ≫ (Theta.toWreathHom f).base
  base : (Theta.toWreathHom g).base = x.base
  apply (i j k) (hij : (SimplexCategory.intervalModBoundary.map b).hom.toFun i.1 = j.1)
    (hjk : (SimplexCategory.intervalModBoundary.map (Theta.toWreathHom f).base).hom.toFun j.1 = k.1)
    (hg) (hx) (v : Fin (fiberLen S k + 1)) : (onVertices g i k hg v : ℕ) =
      2 * onVertices f j k hjk v + (Codiscrete.equivFun
        (show nerve (Codiscrete Bool) _⦋fiberLen S k⦌ from x.fiber i k hx) v).toNat

/-- A place that is passed by a composite map lies over a place between. -/
theorem exists_place {K L M : SimplexCategoryᵒᵖ} (p : K ⟶ L) (q : L ⟶ M)
    {i : (SimplexCategory.intervalModBoundary.obj K).obj.Nonbase}
    {k : (SimplexCategory.intervalModBoundary.obj M).obj.Nonbase}
    (h : (SimplexCategory.intervalModBoundary.map (p ≫ q)).hom.toFun i.1 = k.1) :
    ∃ j : (SimplexCategory.intervalModBoundary.obj L).obj.Nonbase,
      (SimplexCategory.intervalModBoundary.map p).hom.toFun i.1 = j.1 ∧
      (SimplexCategory.intervalModBoundary.map q).hom.toFun j.1 = k.1 := by
  rw [Functor.map_comp] at h
  exact ⟨⟨_, fun e => k.2 (h.symm.trans ((congrArg _ e).trans
    (SimplexCategory.intervalModBoundary.map q).hom.map_point))⟩, rfl, h⟩

section Lift

variable {R S T : Theta (n + 2)} {m : ℕ} {f : S ⟶ T} {b : op ⦋1⦌ ⟶ T.toWreath.base}
  {x : Theta.SuspensionCell (freeIso n) S} {g g' : S ⟶ suspendedChain n m}

/-- There is at most one lift. -/
theorem IsLift.ext (h : IsLift f b x g) (h' : IsLift f b x g') : g = g' := by
  refine Quiver.Hom.unop_inj (Wreath.Hom.ext' (h.base.trans h'.base.symm) fun i k hg hg' => ?_)
  have hx : (SimplexCategory.intervalModBoundary.map x.base).hom.toFun i.1 = k.1 := by
    rw [← h.base]
    exact hg
  obtain ⟨j, hij, hjk⟩ := exists_place _ _ (by rwa [← h.base_eq])
  refine Quiver.Hom.op_inj (toChain_ext (Quiver.Hom.unop_inj ?_))
  ext v
  exact (h.apply i j k hij hjk hg hx v).trans (h'.apply i j k hij hjk hg' hx v).symm

/-- The cell is the parity of its lift. -/
theorem IsLift.parity_eq (h : IsLift f b x g) : parity g = x := by
  refine Theta.SuspensionCell.ext' h.base fun i k hg hx => ?_
  obtain ⟨j, hij, hjk⟩ := exists_place _ _ (by rwa [← h.base_eq])
  apply (Codiscrete.equivFun (X := Bool) (n := fiberLen S k)).injective
  funext v
  change decide ((onVertices g i k hg v : ℕ) % 2 = 1) = _
  rw [h.apply i j k hij hjk hg hx v, Nat.mul_add_mod]
  cases Codiscrete.equivFun (show nerve (Codiscrete Bool) _⦋fiberLen S k⦌ from x.fiber i k hx) v <;>
    rfl

/-- A lift restricts to a lift. -/
theorem IsLift.restrict (h : IsLift f b x g) (φ : R ⟶ S) :
    IsLift (φ ≫ f) b (x.restrict φ) (φ ≫ g) where
  base_eq := by
    change x.base ≫ _ = b ≫ _ ≫ _
    rw [h.base_eq, Category.assoc]
  base := congrArg (· ≫ (Theta.toWreathHom φ).base) h.base
  apply i j l hij hjl hg hx v := by
    obtain ⟨k, hjk, hkl⟩ := exists_place (Theta.toWreathHom f).base (Theta.toWreathHom φ).base hjl
    have hik : (SimplexCategory.intervalModBoundary.map x.base).hom.toFun i.1 = k.1 := by
      rw [h.base_eq, Functor.map_comp, ← hjk, ← hij]
      rfl
    have hik' := hik
    rw [← h.base] at hik'
    rw [onVertices_comp φ g hik' hkl, onVertices_comp φ f hjk hkl, h.apply i j k hij hjk hik' hik,
      Theta.SuspensionCell.restrict_fiber φ x hik hkl]
    rfl

/-- Over a map that is injective on the vertices at each place, cells have lifts. -/
theorem exists_isLift (hb : x.base = b ≫ (Theta.toWreathHom f).base)
    (hf : ∀ j k h, Function.Injective (onVertices f j k h)) (hm : ∀ j, 2 * fiberLen T j + 1 ≤ m) :
    ∃ g : S ⟶ suspendedChain n m, IsLift f b x g := by
  have key : ∀ i k (hx : (SimplexCategory.intervalModBoundary.map x.base).hom.toFun i.1 = k.1),
      ∃ ψ : ⦋fiberLen S k⦌ ⟶ ⦋m⦌, ∀ j
        (_ : (SimplexCategory.intervalModBoundary.map b).hom.toFun i.1 = j.1)
        (hjk : (SimplexCategory.intervalModBoundary.map
          (Theta.toWreathHom f).base).hom.toFun j.1 = k.1) v,
        (ψ.toOrderHom v : ℕ) = 2 * onVertices f j k hjk v + (Codiscrete.equivFun
          (show nerve (Codiscrete Bool) _⦋fiberLen S k⦌ from x.fiber i k hx) v).toNat := by
    intro i k hx
    obtain ⟨j, hij, hjk⟩ := exists_place b (Theta.toWreathHom f).base (by rwa [← hb])
    have hmono : StrictMono (onVertices f j k hjk) :=
      (onVertices f j k hjk).monotone.strictMono_of_injective (hf j k hjk)
    refine ⟨SimplexCategory.mkHom ⟨fun v => ⟨2 * onVertices f j k hjk v + (Codiscrete.equivFun
      (show nerve (Codiscrete Bool) _⦋fiberLen S k⦌ from x.fiber i k hx) v).toNat, ?_⟩, ?_⟩, ?_⟩
    · have h1 := (onVertices f j k hjk v).isLt
      have h2 := Bool.toNat_le (Codiscrete.equivFun
        (show nerve (Codiscrete Bool) _⦋fiberLen S k⦌ from x.fiber i k hx) v)
      have h3 := hm j
      omega
    · intro v w hvw
      rcases hvw.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have h1 : (onVertices f j k hjk v : ℕ) < onVertices f j k hjk w := hmono hlt
        have h2 := Bool.toNat_le (Codiscrete.equivFun
          (show nerve (Codiscrete Bool) _⦋fiberLen S k⦌ from x.fiber i k hx) v)
        refine Fin.mk_le_mk.2 ?_
        omega
    · intro j' hij' hjk' v
      obtain rfl : j = j' := Subtype.ext (hij.symm.trans hij')
      rfl
  choose ψ hψ using key
  exact ⟨Quiver.Hom.op ⟨x.base, fun i k hx => (toChain (op (S.toWreath.fiber k)) (ψ i k hx)).unop⟩,
    hb, rfl, fun i j k hij hjk hg _ v => hψ i k hg j hij hjk v⟩

end Lift

/-- An inert map is injective on the vertices at each place. -/
theorem injective_onVertices {S T : Theta (n + 2)} {f : S ⟶ T} (hf : Theta.inert (n + 2) f)
    (j k h) : Function.Injective (onVertices f j k h) := by
  obtain ⟨c, hc⟩ := (hf.2 j k h).1
  intro v w hvw
  have := congrArg Fin.val hvw
  rw [show (onVertices f j k h v : ℕ) = c + v from hc v,
    show (onVertices f j k h w : ℕ) = c + w from hc w] at this
  exact Fin.ext (Nat.add_left_cancel this)

theorem injective_onVertices_id (T : Theta (n + 2)) (j k h) :
    Function.Injective (onVertices (𝟙 T) j k h) := by
  obtain rfl : j = k := Subtype.ext ((congrArg (fun φ => φ.hom.toFun j.1)
    (SimplexCategory.intervalModBoundary.map_id T.toWreath.base)).symm.trans h)
  exact Function.injective_id

/-- The shapes at the places of `T` are bounded. -/
theorem exists_forall_fiberLen_le (T : Theta (n + 2)) : ∃ m, ∀ j, 2 * fiberLen T j + 1 ≤ m := by
  have : Finite (SimplexCategory.intervalModBoundary.obj T.toWreath.base).obj :=
    (SimplexCategory.intervalModBoundary.obj T.toWreath.base).property
  obtain ⟨m, hm⟩ := (Set.finite_range fun j => 2 * fiberLen T j + 1).bddAbove
  exact ⟨m, fun j => hm ⟨j, rfl⟩⟩

/-- The suspended interval extends along the Segal map of a Segal covering in exactly one way. -/
theorem isLocal_segalMap_suspendedIso {sq : Square (Theta (n + 2))}
    (hsq : Theta.IsSegalCovering sq) :
    (ObjectProperty.singleton (suspendedIso n)).isLocal (Theta.segalMap sq) := by
  obtain ⟨hP, -, -, h₂, h₃, -⟩ := hsq
  obtain ⟨m, hm⟩ := exists_forall_fiberLen_le sq.X₄
  refine isLocal_segalMap sq (fun x y hx₂ hx₃ => ?_) fun x₂ x₃ hx => ?_
  · change Theta.SuspensionCell (freeIso n) sq.X₄ at x y
    change x.restrict sq.f₂₄ = y.restrict sq.f₂₄ at hx₂
    change x.restrict sq.f₃₄ = y.restrict sq.f₃₄ at hx₃
    have hb : x.base = y.base := by
      have : toChain sq.X₄ x.base.unop = toChain sq.X₄ y.base.unop :=
        hP.hom_ext (toChain_ext (congrArg Theta.SuspensionCell.base hx₂))
          (toChain_ext (congrArg Theta.SuspensionCell.base hx₃))
      exact congrArg (fun f => (Theta.toWreathHom f).base) this
    obtain ⟨g, hg⟩ := exists_isLift (f := 𝟙 sq.X₄) (x := x) (Category.comp_id _).symm
      (injective_onVertices_id _) hm
    obtain ⟨g', hg'⟩ := exists_isLift (f := 𝟙 sq.X₄) (b := x.base) (x := y)
      (hb.symm.trans (Category.comp_id _).symm) (injective_onVertices_id _) hm
    rw [← hg.parity_eq, ← hg'.parity_eq]
    refine congrArg _ (hP.hom_ext ((hg.restrict _).ext ?_) ((hg.restrict _).ext ?_))
    · rw [hx₂]
      exact hg'.restrict _
    · rw [hx₃]
      exact hg'.restrict _
  · change Theta.SuspensionCell (freeIso n) sq.X₂ at x₂
    change Theta.SuspensionCell (freeIso n) sq.X₃ at x₃
    change x₂.restrict sq.f₁₂ = x₃.restrict sq.f₁₃ at hx
    have w : sq.f₁₂ ≫ toChain sq.X₂ x₂.base.unop = sq.f₁₃ ≫ toChain sq.X₃ x₃.base.unop :=
      toChain_ext (congrArg Theta.SuspensionCell.base hx)
    let b := (Theta.toWreathHom (hP.desc _ _ w)).base
    have hb₂ : x₂.base = b ≫ (Theta.toWreathHom sq.f₂₄).base :=
      congrArg (fun f => (Theta.toWreathHom f).base) (hP.inl_desc _ _ w).symm
    have hb₃ : x₃.base = b ≫ (Theta.toWreathHom sq.f₃₄).base :=
      congrArg (fun f => (Theta.toWreathHom f).base) (hP.inr_desc _ _ w).symm
    obtain ⟨g₂, hg₂⟩ := exists_isLift hb₂ (injective_onVertices h₂) hm
    obtain ⟨g₃, hg₃⟩ := exists_isLift hb₃ (injective_onVertices h₃) hm
    have hg : sq.f₁₂ ≫ g₂ = sq.f₁₃ ≫ g₃ := by
      refine (hg₂.restrict _).ext ?_
      rw [hx, hP.w]
      exact hg₃.restrict _
    exact ⟨parity (hP.desc g₂ g₃ hg),
      (parity_comp _ _).symm.trans ((congrArg parity (hP.inl_desc g₂ g₃ hg)).trans hg₂.parity_eq),
      (parity_comp _ _).symm.trans ((congrArg parity (hP.inr_desc g₂ g₃ hg)).trans hg₃.parity_eq)⟩

end ComplementaryLemmas.ThetaSets
