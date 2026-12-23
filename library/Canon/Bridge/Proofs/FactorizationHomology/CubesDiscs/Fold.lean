import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Basic
import Canon.Lemmas.FactorizationHomology.Properties.Lift

/-!
# Folding families of single cubes

An object of the collage of cubes with at most one piece has its family folded into one member:
a number of cubes into their union, a piece into itself.  The fold is exact, composition with it
reflects rectilinearity, and morphisms that forget no member lift uniquely along it at either
end, continuously in a parameter.

## Main definitions and results

* `FactorizationHomology.CubeCollage.unionObj`, `fold`, `sideFold`.
* `FactorizationHomology.CubeCollage.existsUnique_sideLift`.
-/

universe w

open CategoryTheory Topology

noncomputable section

namespace FactorizationHomology.CubeCollage

variable {n : ℕ}

/-- The numbers of cubes and the families with one piece. -/
def IsUnary (B : CubeCollage n) : Prop :=
  IsCubes B ∨ (family B).card = 1

/-- The family of an object, in the universe `w`. -/
abbrev upObj (B : CubeCollage n) : FrFam.{w} n :=
  FrFam.of.{w} (family B).piece

/-- A morphism of the collage as one of families, in the universe `w`. -/
def upHom {B C : CubeCollage n} (f : B ⟶ C) : upObj.{w} B ⟶ upObj C :=
  f.1

/-- A number of cubes becomes their union, a family stays. -/
def unionObj : CubeCollage n → FrFam.{w} n :=
  Sum.elim (fun k => FrFam.single (Sum.inl k)) fun X => FrFam.of X.piece

theorem card_unionObj {B : CubeCollage n} (h : IsUnary B) : (unionObj.{w} B).card = 1 := by
  rcases B with k | X
  · rfl
  · exact h.resolve_left (not_isCubes_familyObj X)

/-- One cube among `k`. -/
def cubeIn (k : ℕ) (c : Fin k) : Emb1 (Sum.inl 1 : Piece n) (Sum.inl k) :=
  Emb1.inclCubes (Equiv.sigmaUnique (Fin k) fun _ => Fin 1) c

theorem range_cubeIn {k : ℕ} {c c' : Fin k} (h : c ≠ c') :
    Disjoint (Set.range (cubeIn (n := n) k c).map) (Set.range (cubeIn (n := n) k c').map) :=
  (Emb1.isUnion_inclCubes _).disjoint c c' h

/-- The fold of `k` single cubes into their union. -/
def foldCubes (k : ℕ) : upObj.{w} (cubesObj n k) ⟶ FrFam.single (Sum.inl k) :=
  ⟨fun i => Sum.inr ⟨0, cubeIn k i⟩, fun i i' j ε ε' hne h h' => by
    obtain rfl := congrArg Sigma.fst (Sum.inr.inj h)
    obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
    obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2
    exact range_cubeIn hne⟩

/-- The fold of an object. -/
def fold : ∀ B : CubeCollage n, upObj.{w} B ⟶ unionObj B
  | Sum.inl k => foldCubes k
  | Sum.inr X => 𝟙 (FrFam.of X.piece)

theorem index_fold (B : CubeCollage n) (i) : FrFam.Hom.index (fold.{w} B) i ≠ none := by
  rcases B with k | X
  · exact Option.some_ne_none _
  · exact Option.some_ne_none _

theorem isExact_fold (B : CubeCollage n) : FrFam.Hom.IsExact (fold.{w} B) := by
  rcases B with k | X
  · intro j
    obtain rfl : (0 : Fin 1) = j := Subsingleton.elim (α := Fin 1) _ _
    have hu := Emb1.isUnion_inclCubes (n := n) (Equiv.sigmaUnique (Fin k) fun _ => Fin 1)
    have he : ∀ i : {i // FrFam.Hom.index (foldCubes.{w} (n := n) k) i = some (0 : Fin 1)},
        FrFam.Hom.emb (foldCubes.{w} (n := n) k) i.2 = cubeIn k i.1 := fun i =>
      FrFam.Hom.emb_eq _
        (show (foldCubes.{w} (n := n) k).1 i.1 = Sum.inr ⟨(0 : Fin 1), cubeIn k i.1⟩ from rfl)
    refine ⟨FrFam.Hom.disjoint_emb _, fun q => ?_, fun i => ?_⟩
    · obtain ⟨c, p, hp⟩ := hu.exists_map_eq q
      refine ⟨⟨c, rfl⟩, p, ?_⟩
      exact (congrArg (fun ε : Emb1 (Sum.inl 1 : Piece n) (Sum.inl k) => ε.map p)
        (he ⟨c, rfl⟩)).trans hp
    · exact (congrArg Emb1.HasSmoothInverse (he i)).mpr (hu.hasSmoothInverse i.1)
  · exact FrFam.Hom.isExact_id _

theorem isRectilinear_fold_cubes (k : ℕ) :
    FrFam.Hom.IsRectilinear (fold.{w} (cubesObj n k)) :=
  fun i => Emb1.isRect_inclCubes _ i

/-- A morphism to single cubes is rectilinear if and only if it is one followed by the fold. -/
theorem isRectilinear_comp_fold_iff {k l : ℕ}
    (x : upObj.{w} (cubesObj n k) ⟶ upObj (cubesObj n l)) :
    FrFam.Hom.IsRectilinear (x ≫ fold (cubesObj n l)) ↔ FrFam.Hom.IsRectilinear x := by
  refine ⟨fun hx i => ?_, fun hx => hx.comp (isRectilinear_fold_cubes l)⟩
  have hi := hx i
  rw [FrFam.comp_val] at hi
  rcases hs : x.1 i with v | ⟨p, ε⟩
  · exact trivial
  rw [hs] at hi
  have hcomp := FrFam.Slot.comp_inr_inr (fold.{w} (cubesObj n l)).1 p ε
    (show (fold.{w} (cubesObj n l)).1 p = Sum.inr ⟨(0 : Fin 1), cubeIn l p⟩ from rfl)
  replace hi := hcomp ▸ hi
  obtain ⟨-, hc⟩ := isRectPair_iff.1 hi
  refine isRectPair_iff.2 ⟨ε.injective_map, fun q => ?_⟩
  obtain ⟨j, ρ, hρ⟩ := hc q
  refine ⟨0, ρ, fun y => ⟨?_, fun t => (one_mul _).symm.trans ((hρ y).2 t)⟩⟩
  refine Prod.ext (Subsingleton.elim (α := Fin 1) _ _) ?_
  exact (congrArg Prod.snd (hρ y).1 :)

/-- A morphism of unions is rectilinear if and only if it is one after the fold. -/
theorem isRectilinear_fold_comp_iff {k l : ℕ}
    (y : unionObj.{w} (cubesObj n k) ⟶ unionObj (cubesObj n l)) :
    FrFam.Hom.IsRectilinear (fold (cubesObj n k) ≫ y) ↔ FrFam.Hom.IsRectilinear y := by
  refine ⟨fun hy i => ?_, fun hy => (isRectilinear_fold_cubes k).comp hy⟩
  obtain rfl : (0 : Fin 1) = i := Subsingleton.elim (α := Fin 1) _ _
  rcases hs : y.1 (0 : Fin 1) with v | ⟨j, ε⟩
  · exact trivial
  refine isRectPair_iff.2 ⟨ε.injective_map, fun c => ?_⟩
  have hi : (FrFam.Slot.comp y.1 ((fold (cubesObj n k)).1 c)).IsRect := hy c
  have hcomp := FrFam.Slot.comp_inr_inr (Y := unionObj.{w} (cubesObj n k)) y.1 (0 : Fin 1)
    (cubeIn k c) hs
  replace hi : FrFam.Slot.IsRect (Y := unionObj.{w} (cubesObj n l))
      (Sum.inr ⟨j, ε.comp (cubeIn k c)⟩) :=
    (congrArg FrFam.Slot.IsRect hcomp).mp hi
  obtain ⟨-, hc⟩ := isRectPair_iff.1 hi
  obtain ⟨j', ρ, hρ⟩ := hc 0
  refine ⟨j', ρ, fun z => ⟨(hρ z).1, fun t => ?_⟩⟩
  refine Eq.trans ?_ ((hρ z).2 t)
  exact (mul_one _).symm

/-- The objects at the two ends of the fold. -/
def foldEnd : Fin 2 → CubeCollage n → FrFam.{w} n
  | 0, B => upObj B
  | 1, B => unionObj B

/-- The morphisms to the two ends of the fold. -/
def sideFold : ∀ (s : Fin 2) (B : CubeCollage n), upObj.{w} B ⟶ foldEnd s B
  | 0, B => 𝟙 (upObj B)
  | 1, B => fold B

theorem index_sideFold (s : Fin 2) (B : CubeCollage n) (i) :
    FrFam.Hom.index (sideFold.{w} s B) i ≠ none := by
  fin_cases s
  · exact Option.some_ne_none _
  · exact index_fold B i

theorem isExact_sideFold (s : Fin 2) (B : CubeCollage n) :
    FrFam.Hom.IsExact (sideFold.{w} s B) := by
  fin_cases s
  · exact FrFam.Hom.isExact_id _
  · exact isExact_fold B

/-- A morphism between two ends of the fold over a morphism of the collage that forgets no
member. -/
def IsSideLift (s t : Fin 2) {B C : CubeCollage n} (x : B ⟶ C)
    (y : foldEnd.{w} s B ⟶ foldEnd t C) : Prop :=
  sideFold s B ≫ y = upHom x ≫ sideFold t C ∧ ∀ i, FrFam.Hom.index y i ≠ none

theorem IsSideLift.comp {r s t : Fin 2} {A B C : CubeCollage n} {x : A ⟶ B} {x' : B ⟶ C}
    {y : foldEnd.{w} r A ⟶ foldEnd s B} {y' : foldEnd.{w} s B ⟶ foldEnd t C}
    (h : IsSideLift r s x y) (h' : IsSideLift s t x' y') :
    IsSideLift r t (x ≫ x') (y ≫ y') := by
  refine ⟨?_, fun i => ?_⟩
  · rw [← Category.assoc, h.1, Category.assoc, h'.1, ← Category.assoc]
    rfl
  · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (h.2 i)
    refine ((congrFun ((FrFam.indexFunctor n).map_comp y y') i).trans ?_).trans_ne (h'.2 j)
    show (FrFam.Hom.index y i).bind (FrFam.Hom.index y') = _
    rw [hj]
    rfl

theorem isSideLift_id (s : Fin 2) (B : CubeCollage n) :
    IsSideLift.{w} s s (𝟙 B) (𝟙 (foldEnd s B)) :=
  ⟨(Category.comp_id _).trans (Category.id_comp _).symm, fun i => Option.some_ne_none i⟩

theorem isSideLift_zero {B C : CubeCollage n} (x : B ⟶ C)
    (hx : ∀ i, FrFam.Hom.index x.1 i ≠ none) : IsSideLift.{w} 0 0 x (upHom x) :=
  ⟨(Category.id_comp _).trans (Category.comp_id _).symm, hx⟩

/-- A morphism of collage objects over one of their unions forgets no member. -/
theorem IsSideLift.index_ne_none {s t : Fin 2} {B C : CubeCollage n} {x : B ⟶ C}
    {y : foldEnd.{w} s B ⟶ foldEnd t C} (h : IsSideLift s t x y) (i) :
    FrFam.Hom.index x.1 i ≠ none := by
  intro hx
  have e := congrFun (congrArg FrFam.Hom.index h.1) i
  have h₁ : FrFam.Hom.index (upHom.{w} x ≫ sideFold t C) i = none := by
    refine (congrFun ((FrFam.indexFunctor n).map_comp (upHom.{w} x) (sideFold t C)) i).trans ?_
    show (FrFam.Hom.index x.1 i).bind _ = none
    rw [hx]
    rfl
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (index_sideFold.{w} s B i)
  refine h.2 p (Eq.trans ?_ (e.trans h₁))
  refine Eq.trans ?_ (congrFun ((FrFam.indexFunctor n).map_comp (sideFold.{w} s B) y) i).symm
  show _ = (FrFam.Hom.index (sideFold.{w} s B) i).bind _
  rw [hp]
  rfl

variable {T : Type*} [TopologicalSpace T]

theorem continuous_upHom {B C : CubeCollage n} (x : C(T, B ⟶ C)) :
    Continuous fun τ => upHom.{w} (x τ) :=
  (continuous_subtype_val.comp x.continuous :)

/-- Families of morphisms that forget no member lift uniquely to the ends of the fold. -/
theorem existsUnique_sideLift {s t : Fin 2} (hst : s ≤ t) {B C : CubeCollage n}
    (hC : IsUnary C) (x : C(T, B ⟶ C)) (hx : ∀ τ i, FrFam.Hom.index (x τ).1 i ≠ none) :
    ∃! y : C(T, foldEnd.{w} s B ⟶ foldEnd t C), ∀ τ, IsSideLift s t (x τ) (y τ) := by
  fin_cases t
  · obtain rfl : s = 0 := Fin.le_zero_iff.1 hst
    refine ⟨⟨fun τ => upHom (x τ), continuous_upHom x⟩, fun τ => isSideLift_zero _ (hx τ),
      fun y hy => ContinuousMap.ext fun τ => ?_⟩
    exact ((Category.id_comp _).symm.trans (hy τ).1).trans (Category.comp_id _)
  have hsub : Subsingleton (Fin (foldEnd.{w} 1 C).card) := by
    rw [show (foldEnd.{w} 1 C).card = 1 from card_unionObj hC]
    infer_instance
  let z : T → (upObj.{w} B ⟶ foldEnd 1 C) := fun τ => upHom (x τ) ≫ sideFold 1 C
  have hz : ∀ τ i, FrFam.Hom.index (z τ) i ≠ none := fun τ i => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hx τ i)
    refine ((congrFun ((FrFam.indexFunctor n).map_comp (upHom (x τ)) (sideFold.{w} 1 C))
      i).trans (show _ = FrFam.Hom.index (sideFold.{w} 1 C) j from ?_)).trans_ne
      (index_sideFold.{w} 1 C j)
    show (FrFam.Hom.index (x τ).1 i).bind _ = _
    rw [hj]
    rfl
  let j₀ : Fin (foldEnd.{w} 1 C).card := ⟨0, (card_unionObj hC).symm ▸ Nat.one_pos⟩
  obtain ⟨y, hy, hyi, hyc⟩ := (isExact_sideFold s B).exists_comp_eq z
    ((FrFam.continuous_comp _ _ _).comp ((continuous_upHom x).prodMk continuous_const))
    (fun _ => some j₀) fun τ i => by
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hz τ i)
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (index_sideFold.{w} s B i)
      rw [hj, hp]
      exact congrArg some (Subsingleton.elim _ _)
  refine ⟨⟨y, hy⟩, fun τ => ⟨hyc τ, fun i =>
    (congrFun (hyi τ) i).trans_ne (Option.some_ne_none _)⟩,
    fun y' hy' => ContinuousMap.ext fun τ => ?_⟩
  refine (isExact_sideFold s B).hom_ext (funext fun i => ?_) ((hy' τ).1.trans (hyc τ).symm)
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 ((hy' τ).2 i)
  exact hj.trans ((congrArg some (@Subsingleton.elim _ hsub j j₀)).trans (congrFun (hyi τ) i).symm)

theorem eq_of_unionObj_eq {B C : CubeCollage n} (hB : IsCubes B) (hC : IsCubes C)
    (e : unionObj.{w} B = unionObj C) : B = C := by
  rcases B with k | Y
  · rcases C with l | Z
    · exact congrArg Sum.inl (Sum.inl.inj (congrFun (eq_of_heq (Sigma.mk.inj e).2) (0 : Fin 1)))
    · exact Bool.noConfusion hC
  · exact Bool.noConfusion hB

/-- Between cubes a morphism over one of their unions is rectilinear. -/
theorem IsSideLift.isRectilinear_of_isCubes {B C : CubeCollage n} {x : B ⟶ C}
    {y : foldEnd.{w} 1 B ⟶ foldEnd 1 C} (h : IsSideLift 1 1 x y) (hB : IsCubes B)
    (hC : IsCubes C) : FrFam.Hom.IsRectilinear y := by
  obtain ⟨k, rfl⟩ : ∃ k, cubesObj n k = B := by
    rcases B with k | Y
    · exact ⟨k, rfl⟩
    · exact Bool.noConfusion hB
  obtain ⟨l, rfl⟩ : ∃ l, cubesObj n l = C := by
    rcases C with l | Y
    · exact ⟨l, rfl⟩
    · exact Bool.noConfusion hC
  exact (isRectilinear_fold_comp_iff y).1 ((congrArg FrFam.Hom.IsRectilinear h.1).mpr
    ((isRectilinear_comp_fold_iff (upHom x)).2 (x.2.1 rfl rfl)))

/-- Families of morphisms between the unions, rectilinear between cubes, come uniquely from
the collage. -/
theorem existsUnique_collageLift [PreconnectedSpace T] [Nonempty T] {B C : CubeCollage n}
    (hBC : IsCubes C → IsCubes B) (y : C(T, unionObj.{w} B ⟶ unionObj C))
    (hy : ∀ τ i, FrFam.Hom.index (y τ) i ≠ none)
    (hr : IsCubes B → IsCubes C → ∀ τ, FrFam.Hom.IsRectilinear (y τ)) :
    ∃! x : C(T, B ⟶ C), ∀ τ, IsSideLift 1 1 (x τ) (y τ) := by
  obtain ⟨l, rfl⟩ | ⟨Y, rfl⟩ : (∃ l, cubesObj n l = C) ∨ ∃ Y, familyObj Y = C := by
    rcases C with l | Y
    exacts [Or.inl ⟨l, rfl⟩, Or.inr ⟨Y, rfl⟩]
  · obtain ⟨k, rfl⟩ : ∃ k, cubesObj n k = B := by
      rcases B with k | Z
      · exact ⟨k, rfl⟩
      · exact Bool.noConfusion (hBC rfl)
    have hz : Continuous fun τ => fold.{w} (cubesObj n k) ≫ y τ :=
      (FrFam.continuous_comp _ _ _).comp (continuous_const.prodMk y.continuous)
    have hb := (isExact_fold (cubesObj n l)).bijective_comp (index_fold (cubesObj n l))
      (A := upObj.{w} (cubesObj n k)) (fun _ => rfl) (T := T)
    obtain ⟨x, hx⟩ := hb.2 ⟨_, hz⟩
    have hxe : ∀ τ, x τ ≫ fold (cubesObj n l) = fold (cubesObj n k) ≫ y τ :=
      fun τ => DFunLike.congr_fun hx τ
    have hxr : ∀ τ, FrFam.Hom.IsRectilinear (x τ) := fun τ =>
      (isRectilinear_comp_fold_iff _).1 ((congrArg FrFam.Hom.IsRectilinear (hxe τ)).mpr
        ((isRectilinear_fold_comp_iff _).2 (hr rfl rfl τ)))
    let X : C(T, cubesObj n k ⟶ cubesObj n l) :=
      ⟨fun τ => ⟨x τ, fun _ _ => hxr τ, fun _ => rfl⟩, x.continuous.subtype_mk _⟩
    refine ⟨X, fun τ => ⟨(hxe τ).symm, hy τ⟩, fun X' hX' => ?_⟩
    have h : (⟨fun τ => upHom.{w} (X' τ), continuous_upHom X'⟩ :
        C(T, upObj.{w} (cubesObj n k) ⟶ upObj (cubesObj n l))) = x :=
      hb.1 (ContinuousMap.ext fun τ => (hX' τ).1.symm.trans (hxe τ).symm)
    exact ContinuousMap.ext fun τ => Subtype.ext (DFunLike.congr_fun h τ)
  · have hz : Continuous fun τ => fold.{w} B ≫ y τ :=
      (FrFam.continuous_comp _ _ _).comp (continuous_const.prodMk y.continuous)
    let f : ∀ τ, B ⟶ familyObj Y := fun τ => ⟨(fold.{w} B ≫ y τ :),
      fun _ h => absurd h (not_isCubes_familyObj Y), fun h => absurd h (not_isCubes_familyObj Y)⟩
    let X : C(T, B ⟶ familyObj Y) := ⟨f, hz.subtype_mk _⟩
    exact ⟨X, fun τ => ⟨(Category.comp_id (fold.{w} B ≫ y τ)).symm, hy τ⟩,
      fun X' hX' => ContinuousMap.ext fun τ => Subtype.ext
        ((Category.comp_id (upHom.{w} (X' τ))).symm.trans (hX' τ).1.symm :)⟩

end FactorizationHomology.CubeCollage
