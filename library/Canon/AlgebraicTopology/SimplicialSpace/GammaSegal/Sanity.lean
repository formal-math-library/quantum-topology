import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Lemmas.SSet.KanHomotopy
import Canon.Lemmas.SSet.Anodyne
import Canon.Lemmas.SimplicialPresheaf.Cotensor
import Canon.Lemmas.SimplicialPresheaf.External
import Canon.Lemmas.SimplicialPresheaf.SegalLocal
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal.Widening.CheckSpecialSegalMap
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal.Widening.RecoversSource

open CategoryTheory Limits MonoidalCategory Opposite Simplicial CategoryTheory.FinPointed

noncomputable section

universe u

namespace GammaSegalSanity

/-- The empty simplicial set. -/
def emptySSet : SSet.{u} := (Functor.const _).obj PEmpty

/-- The empty simplicial set is a Kan complex (every horn in it is vacuous). -/
theorem kanComplex_emptySSet : SSet.KanComplex emptySSet.{u} := by
  rw [SSet.KanComplex.iff]
  intro n i f _
  obtain ⟨j, hj⟩ := exists_ne i
  exact PEmpty.elim (SSet.yonedaEquiv (f j hj))

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem weakEquivalences_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SSet.weakEquivalences f := by
  intro Z _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' ⟨H⟩ => ?_⟩
  · simpa only [IsIso.hom_inv_id_assoc] using
      (⟨SSet.RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy g g))
  · have H' : SSet.Homotopy (inv f ≫ f ≫ h) (inv f ≫ f ≫ h') :=
      { h := inv f ▷ Δ[1] ≫ H.h
        h₀ := by rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]; rfl
        h₁ := by rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]; rfl
        rel := by
          ext n ⟨⟨x, hx⟩, _⟩
          simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx }
    simpa only [IsIso.inv_hom_id_assoc] using (⟨H'⟩ : Nonempty _)

/-- Morphisms of `Γ^op` are determined by their underlying functions. -/
theorem hom_ext' {a b : FinPointed} {f g : a ⟶ b} (h : ∀ i, f.hom.toFun i = g.hom.toFun i) :
    f = g :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext h))

/-- The map `⟨0⟩ → ⟨n⟩`. -/
def zeroTo (n : FinPointed) : of 0 ⟶ n := ofPartial (m := 0) (n := n) Fin.elim0

/-- `⟨0⟩ → ⟨n⟩` is active (vacuously). -/
theorem zeroTo_active (n : FinPointed) : IsActive (zeroTo n) := fun i _ => by
  rcases i with _ | ⟨⟨_, ⟨⟩⟩⟩; rfl

/-- There is only one map out of `⟨0⟩`. -/
theorem hom_from_zero_ext {n : FinPointed} (f g : of 0 ⟶ n) : f = g := hom_ext' fun i => by
  rcases i with _ | ⟨⟨_, ⟨⟩⟩⟩
  exact f.hom.map_point.trans g.hom.map_point.symm

/-- The swap of `⟨2⟩`. -/
def swap2 : of 2 ⟶ of 2 := ofPartial fun j => some (Fin.rev j)

/-- The terminal Γ-set (one point at every `⟨n⟩`). -/
def pt : GammaObject Type := (Functor.const FinPointed).obj PUnit

/-- The discrete simplicial set on a type. -/
abbrev constSSet (T : Type u) : SSet.{u} := (Functor.const _).obj T

/-- A map into a discrete simplicial set is constant along simplicial operators. -/
theorem app_map_const {Y : SSet.{u}} {T : Type u} (φ : Y ⟶ constSSet T) {m n : SimplexCategoryᵒᵖ}
    (θ : m ⟶ n) (y : Y.obj m) : φ.app n (Y.map θ y) = φ.app m y :=
  NatTrans.naturality_apply φ θ y

/-- A map `Δ[m] ⟶ constSSet T` is constant, with value `yonedaEquiv φ`. -/
theorem app_stdSimplex_const {m : ℕ} {T : Type u} (φ : Δ[m] ⟶ constSSet T)
    {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k) : φ.app k y = SSet.yonedaEquiv φ := by
  have hy : y = Δ[m].map (SSet.stdSimplex.objEquiv y).op (SSet.yonedaEquiv (𝟙 Δ[m])) := by
    rw [SSet.stdSimplex.map_objEquiv_op_apply, Equiv.symm_apply_apply]; rfl
  rw [hy, app_map_const, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- Discrete simplicial sets are Kan complexes (every horn has constant faces). -/
theorem kanComplex_const (T : Type u) : SSet.KanComplex (constSSet T) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨j, hj⟩ := exists_ne i
  have key : ∀ k (hk : k ≠ i), SSet.yonedaEquiv (f k hk) = SSet.yonedaEquiv (f j hj) := by
    intro k hk
    cases n with
    | zero => obtain rfl : k = j := by omega
              rfl
    | succ n =>
      have hδ : ∀ (a : Fin (n + 2)) (g : Δ[n + 1] ⟶ constSSet T),
          SSet.yonedaEquiv (SSet.stdSimplex.δ a ≫ g) = SSet.yonedaEquiv g := fun a g => by
        rw [SSet.yonedaEquiv_comp, app_stdSimplex_const]
      rcases lt_trichotomy k j with h | rfl | h
      · rw [← hδ (j.pred (Fin.ne_zero_of_lt h)) (f k hk),
          ← hδ (k.castPred (Fin.ne_last_of_lt h)) (f j hj), hf k j hk hj h]
      · rfl
      · rw [← hδ (j.castPred (Fin.ne_last_of_lt h)) (f k hk),
          ← hδ (k.pred (Fin.ne_zero_of_lt h)) (f j hj), hf j k hj hk h]
  refine ⟨SSet.yonedaEquiv.symm (show T from SSet.yonedaEquiv (f j hj)), fun k hk => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, app_stdSimplex_const, Equiv.apply_symm_apply, key k hk]

/-- The only endomorphism of `⦋0⦌` is the identity. -/
theorem hom_zero_zero (θ : ⦋0⦌ ⟶ ⦋0⦌) : θ = 𝟙 _ :=
  have : Mono θ := (SimplexCategory.mono_iff_injective (f := θ)).2 fun _ _ _ =>
    Subsingleton.elim (α := Fin 1) _ _
  SimplexCategory.eq_id_of_mono θ

/-- Homotopic maps into a discrete simplicial set are equal. -/
theorem eq_of_homotopy_const {A : SSet.{u}} {T : Type u} {f g : A ⟶ constSSet T}
    (H : SSet.Homotopy f g) : f = g := by
  have h0 : ∀ a : A _⦋0⦌, f.app _ a = g.app _ a := by
    intro a
    let z : (A ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
      (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, SSet.yonedaEquiv (𝟙 Δ[1]))
    have e0 : SSet.ι₀.app _ a = (A ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.δ 1).op z := by
      refine Prod.ext ?_ ?_
      · change a = A.map _ (A.map _ a)
        rw [← Functor.map_comp_apply, ← op_comp, hom_zero_zero (_ ≫ _), op_id,
          Functor.map_id_apply]
      · ext j; fin_cases j; rfl
    have e1 : SSet.ι₁.app _ a = (A ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.δ 0).op z := by
      refine Prod.ext ?_ ?_
      · change a = A.map _ (A.map _ a)
        rw [← Functor.map_comp_apply, ← op_comp, hom_zero_zero (_ ≫ _), op_id,
          Functor.map_id_apply]
      · ext j; fin_cases j; rfl
    have hf := congrArg (fun φ : A ⟶ constSSet T => φ.app (op ⦋0⦌) a) H.h₀
    have hg := congrArg (fun φ : A ⟶ constSSet T => φ.app (op ⦋0⦌) a) H.h₁
    refine hf.symm.trans (Eq.trans ?_ hg)
    change H.h.app _ (SSet.ι₀.app _ a) = H.h.app _ (SSet.ι₁.app _ a)
    rw [e0, e1, app_map_const, app_map_const]
  ext n a
  exact (app_map_const f (SimplexCategory.const ⦋0⦌ n.unop 0).op a).symm.trans
    ((h0 _).trans (app_map_const g _ a))

/-- A weak equivalence is cancellable against maps into a discrete simplicial set. -/
theorem weakEquivalences_cancel_const {A B : SSet.{u}} {f : A ⟶ B} (hf : SSet.weakEquivalences f)
    {T : Type u} {h h' : B ⟶ constSSet T} (e : f ≫ h = f ≫ h') : h = h' := by
  obtain ⟨H⟩ := (hf _ (kanComplex_const T)).2 h h'
    (e ▸ (⟨SSet.RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy (f ≫ h) (f ≫ h))))
  exact eq_of_homotopy_const H

/-- Maps into a discrete simplicial set extend along a weak equivalence. -/
theorem weakEquivalences_extend_const {A B : SSet.{u}} {f : A ⟶ B} (hf : SSet.weakEquivalences f)
    {T : Type u} (g : A ⟶ constSSet T) : ∃ h : B ⟶ constSSet T, f ≫ h = g := by
  obtain ⟨h, ⟨H⟩⟩ := (hf _ (kanComplex_const T)).1 g
  exact ⟨h, eq_of_homotopy_const H⟩

/-- The edge `0 → 1` of `Λ[2, 1]`. -/
def hornEdge₀₁ : (Λ[2, 1] : SSet.{0}) _⦋1⦌ := SSet.horn.face 1 2 (by decide)

/-- The edge `1 → 2` of `Λ[2, 1]`. -/
def hornEdge₁₂ : (Λ[2, 1] : SSet.{0}) _⦋1⦌ := SSet.horn.face 1 0 (by decide)

/-- No 2-simplex of `Λ[2, 1]` has spine `(0 → 1, 1 → 2)`. -/
theorem horn₂₁_no_filler (σ : (Λ[2, 1] : SSet.{0}) _⦋1 + 1⦌)
    (h₀ : (Λ[2, 1] : SSet.{0}).map (SimplexCategory.subinterval 0 1 (by omega)).op σ = hornEdge₀₁)
    (h₁ : (Λ[2, 1] : SSet.{0}).map (SimplexCategory.subinterval 1 1 le_rfl).op σ = hornEdge₁₂) :
    False := by
  obtain ⟨x, hx⟩ := σ
  have a0 := congrArg (fun s : (Λ[2, 1] : SSet.{0}) _⦋1⦌ => (s.1 : Δ[2] _⦋1⦌) 0) h₀
  have a2 := congrArg (fun s : (Λ[2, 1] : SSet.{0}) _⦋1⦌ => (s.1 : Δ[2] _⦋1⦌) 1) h₁
  change x 0 = 0 at a0
  change x 2 = 2 at a2
  obtain ⟨j, hj, hjx⟩ := (SSet.mem_horn_iff_notMem_range x 1).1 hx
  fin_cases j
  · exact hjx ⟨0, a0⟩
  · exact hj rfl
  · exact hjx ⟨2, a2⟩

/-- A simplicial set with no vertex maps to every simplicial set. -/
def toOfIsEmpty (K : SSet.{u}) (hK : IsEmpty (K _⦋0⦌)) (Y : SSet.{u}) : K ⟶ Y where
  app n := ↾fun x => (hK.false (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim
  naturality n m θ := by
    ext x
    exact (hK.false (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim

/-- Two maps out of a simplicial set with no vertex are equal. -/
theorem hom_ext_of_isEmpty {K Y : SSet.{u}} (hK : IsEmpty (K _⦋0⦌)) (f g : K ⟶ Y) : f = g := by
  ext n x
  exact (hK.false (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim

/-- A map between simplicial sets with no vertices is a weak equivalence. -/
theorem weakEquivalences_of_isEmpty {A B : SSet.{u}} (f : A ⟶ B) (hA : IsEmpty (A _⦋0⦌))
    (hB : IsEmpty (B _⦋0⦌)) : SSet.weakEquivalences f :=
  have : IsIso f := ⟨⟨toOfIsEmpty B hB A, hom_ext_of_isEmpty hA _ _, hom_ext_of_isEmpty hB _ _⟩⟩
  weakEquivalences_of_isIso f

/-- A weak equivalence out of a simplicial set with no vertex has no vertex in its target
(test against the discrete simplicial set on `Prop`). -/
theorem isEmpty_of_weakEquivalences {A B : SSet.{u}} {f : A ⟶ B} (hf : SSet.weakEquivalences f)
    (hA : IsEmpty (A _⦋0⦌)) : IsEmpty (B _⦋0⦌) := by
  refine ⟨fun b => ?_⟩
  have h := weakEquivalences_cancel_const (T := ULift.{u} Prop)
    (h := { app _ := ↾fun _ => ULift.up True }) (h' := { app _ := ↾fun _ => ULift.up False }) hf
    (hom_ext_of_isEmpty hA _ _)
  exact (congrArg (fun φ : B ⟶ constSSet (ULift.{u} Prop) => (φ.app (op ⦋0⦌) b).down) h).mp
    trivial

/-- A `0`-simplex of `Map(A, Z)` is a map `A ⟶ Z`. -/
def homOfMappingSpaceVertex {J : Type u} [SmallCategory J] {A Z : J ⥤ SSet.{u}}
    (m : (SimplicialPresheaf.mappingSpace A Z) _⦋0⦌) : A ⟶ Z :=
  (Enriched.FunctorCategory.homEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm m)

/-- A map `A ⟶ Z` is a `0`-simplex of `Map(A, Z)`. -/
def mappingSpaceVertexOfHom {J : Type u} [SmallCategory J] {A Z : J ⥤ SSet.{u}} (g : A ⟶ Z) :
    (SimplicialPresheaf.mappingSpace A Z) _⦋0⦌ :=
  SSet.unitHomEquiv _ (Enriched.FunctorCategory.homEquiv SSet.{u} g)

/-- No map from a levelwise discrete simplicial presheaf with a simplex to the empty one. -/
theorem isEmpty_hom_discrete {K : SSet.{0}} {m : ℕ} (k : K _⦋m⦌) :
    IsEmpty (SimplicialPresheaf.discrete.obj K ⟶ (Functor.const _).obj emptySSet.{0}) :=
  ⟨fun g => PEmpty.elim ((g.app (op ⦋m⦌)).app (op ⦋0⦌) k)⟩

/-- `Sym² Y_⟨1⟩ = Y_⟨2⟩ / Σ₂`, the Γ-set `⟨k⟩ ↦ Sym2 ⟨k⟩` (unordered pairs of points). -/
def sym2Y1 : GammaObject Type where
  obj k := Sym2 (Option (Fin k))
  map f := ↾(Sym2.map f.hom.toFun)
  map_id _ := by
    ext x : 3
    exact congrFun Sym2.map_id x
  map_comp f g := by
    ext x : 3
    exact (Sym2.map_map (g := g.hom.toFun) (f := f.hom.toFun) x).symm

/-- The unordered pair `{1, 2}` is indecomposable in `Sym² Y_⟨1⟩`. -/
theorem isIndecomposable_sym2Y1 :
    GammaObject.IsIndecomposable sym2Y1 (k := of 2) s(some 0, some 1) := by
  intro m γ y hγ hy
  induction y using Sym2.ind with | _ a b => ?_
  change Sym2.map γ.hom.toFun s(a, b) = s(some 0, some 1) at hy
  rw [Sym2.map_mk, Sym2.eq_iff] at hy
  wlog h : γ.hom.toFun a = some 0 ∧ γ.hom.toFun b = some 1 generalizing a b
  · obtain ⟨δ, hδ, e, c⟩ := this b a (Or.inl (hy.resolve_left h).symm) (hy.resolve_left h).symm
    exact ⟨δ, hδ, e.trans Sym2.eq_swap, c⟩
  have hp : γ.hom.toFun none = none := γ.hom.map_point
  refine ⟨ofPartial (m := 2) (n := m) fun i => if i = 0 then a else b, fun i hi => ?_, ?_, ?_⟩
  · rcases i with _ | i
    · rfl
    · fin_cases i
      · change a = none at hi
        rw [hi, hp] at h
        exact absurd h.1 (by simp)
      · change b = none at hi
        rw [hi, hp] at h
        exact absurd h.2 (by simp)
  · rfl
  · exact hom_ext' fun i => by
      rcases i with _ | i
      · exact hp
      · fin_cases i
        · exact h.1
        · exact h.2

/-- `Δ[0]` has one simplex in each degree. -/
theorem stdSimplex_zero_ext {c : SimplexCategoryᵒᵖ} (y z : (Δ[0] : SSet.{u}).obj c) : y = z :=
  SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (by
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)))

/-- The simplicial hom `K ⟶[SSet] Δ[0]` is terminal (its maps in are `HomObj`s, which are
unique). -/
def isTerminal_eHom_point (K : SSet.{u}) :
    IsTerminal (Functor.functorHom K (Δ[0] : SSet.{u})) :=
  IsTerminal.ofUniqueHom
    (fun X => (Functor.functorHomEquiv K Δ[0] X).symm
      (Functor.HomObj.ofNatTrans (SSet.stdSimplex.isTerminalObj₀.from K)))
    (fun X m => (Functor.functorHomEquiv K Δ[0] X).injective (Functor.HomObj.ext (by
      funext c a
      ext x
      exact stdSimplex_zero_ext _ _)))

/-- `Map(A, ∗)` into the terminal simplicial presheaf is terminal. -/
def isTerminal_mappingSpace_point {J : Type u} [SmallCategory J] (A : J ⥤ SSet.{u}) :
    IsTerminal (SimplicialPresheaf.mappingSpace A ((Functor.const J).obj (Δ[0] : SSet.{u}))) :=
  IsTerminal.ofUniqueHom
    (fun X => end_.lift (fun j => (isTerminal_eHom_point (A.obj j)).from X)
      (fun _ _ _ => (isTerminal_eHom_point _).hom_ext _ _))
    (fun _ _ => end_.hom_ext fun _ => (isTerminal_eHom_point _).hom_ext _ _)

/-- The terminal simplicial presheaf is injectively fibrant. -/
theorem injectiveFibrations_point (J : Type u) [SmallCategory J] :
    SimplicialPresheaf.injectiveFibrations J
      (terminal.from ((Functor.const J).obj (Δ[0] : SSet.{u}))) := by
  have : IsIso (terminal.from ((Functor.const J).obj (Δ[0] : SSet.{u}))) :=
    ⟨⟨{ app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
        naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ },
      NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
      terminal.hom_ext _ _⟩⟩
  exact fun _ _ _ _ => inferInstance

end GammaSegalSanity

open GammaSegalSanity

namespace CategoryTheory

/-- Multiplying a 1-tuple is the identity: `X(φ_⟨1⟩) = id`. -/
theorem GammaObject.multiplication_one {C : Type*} [Category C] (X : GammaObject C) :
    X.multiplication 1 = 𝟙 _ := by
  have h : fold 1 = 𝟙 (of 1) := hom_ext' fun i => by
    rcases i with _ | i
    · rfl
    · rw [Subsingleton.elim i 0]; rfl
  rw [GammaObject.multiplication, h, X.map_id]

/-- The only component of `δ_⟨1⟩` is the identity. -/
theorem GammaObject.segalMap_one_π {C : Type*} [Category C] [HasFiniteProducts C]
    (X : GammaObject C) : X.segalMap 1 ≫ Pi.π _ 0 = 𝟙 _ := by
  have h : proj 1 0 = 𝟙 (of 1) := hom_ext' fun i => by
    rcases i with _ | i
    · rfl
    · rw [Subsingleton.elim i 0]; rfl
  rw [GammaObject.segalMap, Pi.lift_π, h, X.map_id]

/-- The multiplication `X⟨2⟩ → X⟨1⟩` is invariant under the swap of `⟨2⟩` (commutativity). -/
theorem GammaObject.map_swap_multiplication {C : Type*} [Category C] (X : GammaObject C) :
    X.map swap2 ≫ X.multiplication 2 = X.multiplication 2 := by
  rw [GammaObject.multiplication, ← X.map_comp]
  congr 1
  exact hom_ext' fun i => by rcases i with _ | i <;> rfl

/-- The swap of `⟨2⟩` exchanges the two components of `δ_⟨2⟩`. -/
theorem GammaObject.map_swap_segalMap_π {C : Type*} [Category C] [HasFiniteProducts C]
    (X : GammaObject C) : X.map swap2 ≫ X.segalMap 2 ≫ Pi.π _ 0 = X.segalMap 2 ≫ Pi.π _ 1 := by
  rw [GammaObject.segalMap, Pi.lift_π, Pi.lift_π, ← X.map_comp]
  congr 1
  exact hom_ext' fun i => by
    rcases i with _ | i
    · rfl
    · fin_cases i <;> rfl

/-- The empty Γ-space is not special: `X⟨0⟩ = ∅` is not contractible. -/
theorem GammaObject.not_isSpecial_empty :
    ¬ GammaObject.IsSpecial ((Functor.const FinPointed).obj emptySSet.{u}) := by
  rintro ⟨-, h⟩
  obtain ⟨k, -⟩ := (h _ kanComplex_emptySSet).1 (𝟙 _)
  exact PEmpty.elim (SSet.yonedaEquiv k)

/-- The terminal Γ-space (a point at every `⟨n⟩`) is special. -/
theorem GammaObject.isSpecial_point :
    GammaObject.IsSpecial ((Functor.const FinPointed).obj (Δ[0] : SSet.{u})) := by
  refine ⟨fun k l => ?_, ?_⟩
  · show SSet.weakEquivalences (prod.lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})))
    have : IsIso (prod.lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))) :=
      ⟨⟨prod.fst, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
        prod.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
    exact weakEquivalences_of_isIso _
  · have h : SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    show SSet.weakEquivalences (SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}))
    rw [h]
    exact weakEquivalences_of_isIso _

/-- The terminal Δ-space (a point in every degree) satisfies the special Δ-condition. -/
theorem SimplicialPresheaf.isSegalSpecial_point :
    SimplicialPresheaf.IsSegalSpecial
      ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u})) := by
  have : IsIso (terminal.from ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u}))) :=
    ⟨⟨{ app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
        naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ },
      NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
      terminal.hom_ext _ _⟩⟩
  refine ⟨_, 𝟙 _, fun j => weakEquivalences_of_isIso (𝟙 (Δ[0] : SSet.{u})),
    fun _ _ _ _ => inferInstance, fun a b => ?_⟩
  have : IsIso (SimplicialPresheaf.deltaSegalMap
      ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u})) a b) :=
    ⟨⟨pullback.fst _ _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
  exact weakEquivalences_of_isIso _

/-- An injectively fibrant Δ-space whose maps `X_{a+b} → X_a ×_{X_0} X_b` are weak equivalences
satisfies the special Δ-condition (no isomorphism is required). -/
theorem SimplicialPresheaf.isSegalSpecial_of_fibrant (X : SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (hX : SimplicialPresheaf.injectiveFibrations _ (terminal.from X))
    (h : ∀ a b : ℕ, SSet.weakEquivalences (SimplicialPresheaf.deltaSegalMap X a b)) :
    SimplicialPresheaf.IsSegalSpecial X :=
  ⟨X, 𝟙 X, fun j => weakEquivalences_of_isIso (𝟙 (X.obj j)), hX, h⟩

/-- For an injectively fibrant Δ-space `X`, Segal's special Δ-condition is the condition on `X`
itself: every map `X_{a+b} ⟶ X_a ×_{X_0} X_b` is a weak equivalence. So a fibrant `X` is its own
replacement, and the condition does not depend on the replacement chosen: `X` is a retract up to
homotopy of any of them, compatibly with the Segal maps. -/
theorem SimplicialPresheaf.isSegalSpecial_iff_of_fibrant (X : SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (hX : SimplicialPresheaf.injectiveFibrations _ (terminal.from X)) :
    SimplicialPresheaf.IsSegalSpecial X ↔
      ∀ a b : ℕ, SSet.weakEquivalences (SimplicialPresheaf.deltaSegalMap X a b) := by
  refine ⟨fun ⟨R, j, hj, _, hR⟩ a b => ?_, SimplicialPresheaf.isSegalSpecial_of_fibrant X hX⟩
  obtain ⟨r, h, h₀, h₁⟩ := exists_homotopyInverse j hj hX
  refine weakEquivalences_of_homotopyRetract (j.app _) (r.app _)
    (segalPullbackMap j a b) (segalPullbackMap r a b) (deltaSegalMap_naturality j a b) ?_
    ⟨homotopyMk (h.app _) (h₀ _) (h₁ _)⟩ ?_ (hR a b)
  · rw [deltaSegalMap_naturality r a b]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  · rw [← segalPullbackMap_comp]
    exact ⟨segalPullbackHomotopy h h₀
      (fun k => (h₁ k).trans (NatTrans.comp_app j r k).symm) a b⟩

/-- The special Δ-condition passes back along a levelwise weak equivalence `Y ⟶ X`: a fibrant
replacement of `X` is one of `Y`. It depends on the levelwise weak homotopy type only. -/
theorem SimplicialPresheaf.IsSegalSpecial.of_injectiveWeakEquivalences
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (w : Y ⟶ X)
    (hw : SimplicialPresheaf.injectiveWeakEquivalences _ w)
    (hX : SimplicialPresheaf.IsSegalSpecial X) : SimplicialPresheaf.IsSegalSpecial Y := by
  obtain ⟨R, j, hj, hR, hs⟩ := hX
  exact ⟨R, w ≫ j, fun n => SSet.KanHomotopy.weakEquivalences_comp (hw n) (hj n), hR, hs⟩

/-- A levelwise weakly contractible Δ-space satisfies the special Δ-condition, whatever its maps
`Y_{a+b} → Y_a ×_{Y_0} Y_b` are: the point is a fibrant replacement of it. No Segal map of `Y`
itself has to be an isomorphism. -/
theorem SimplicialPresheaf.isSegalSpecial_of_contractible (Y : SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (hY : ∀ n, SSet.weakEquivalences (SSet.stdSimplex.isTerminalObj₀.from (Y.obj n))) :
    SimplicialPresheaf.IsSegalSpecial Y :=
  SimplicialPresheaf.IsSegalSpecial.of_injectiveWeakEquivalences
    (X := (Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u}))
    { app := fun n => SSet.stdSimplex.isTerminalObj₀.from (Y.obj n)
      naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
    hY SimplicialPresheaf.isSegalSpecial_point

/-- `τ : ∅ → Y_⟨0⟩` is among the localising maps of the Γ-space model structure. -/
theorem GammaObject.localizingMaps_basepoint :
    GammaObject.localizingMaps (initial.to (GammaObject.representable.obj (op (of 0)))) :=
  (MorphismProperty.sup_iff _ _ _).2 (Or.inr (MorphismProperty.ofHoms.mk ()))

/-- Every `t_{κ,ℓ}` is among the localising maps of the Γ-space model structure. -/
theorem GammaObject.localizingMaps_segal (k l : ℕ) :
    GammaObject.localizingMaps (GammaObject.segalLocalizer k l) :=
  (MorphismProperty.sup_iff _ _ _).2 (Or.inl (MorphismProperty.ofHoms.mk (k, l)))

/-- Rezk's completeness map `x : N(J) → Y_[0]` is among the localising maps. -/
theorem SimplicialPresheaf.rezkLocalizingMaps_completeness :
    SimplicialPresheaf.rezkLocalizingMaps
      (SimplicialPresheaf.discrete.map (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso)) :=
  (MorphismProperty.sup_iff _ _ _).2 (Or.inr (MorphismProperty.ofHoms.mk ()))

/-- Every `φ_{a,b}` is among the localising maps of the Rezk model structure. -/
theorem SimplicialPresheaf.rezkLocalizingMaps_segal (a b : ℕ) :
    SimplicialPresheaf.rezkLocalizingMaps (SimplicialPresheaf.deltaSegalLocalizer a b) :=
  (MorphismProperty.sup_iff _ _ _).2 (Or.inl (MorphismProperty.ofHoms.mk (a, b)))

/-- The generators `t_{κ,ℓ}` and `τ` are weak equivalences of the Γ-space model structure. -/
theorem GammaObject.localizingMaps_le_localWeakEquivalences :
    GammaObject.localizingMaps ≤
      SimplicialPresheaf.localWeakEquivalences GammaObject.localizingMaps :=
  fun _ _ f hf _ hZ => hZ.2 f hf

/-- Degenerate case: localising at every map makes every map a local weak equivalence. -/
theorem SimplicialPresheaf.localWeakEquivalences_top {J : Type u} [SmallCategory J] :
    SimplicialPresheaf.localWeakEquivalences (⊤ : MorphismProperty (J ⥤ SSet.{u})) = ⊤ := by
  ext A B f
  exact ⟨fun _ => trivial, fun _ Z hZ => hZ.2 f trivial⟩

/-- The constant empty Γ-space is not local: `τ : ∅ → Y_⟨0⟩` would make
`Map(Y_⟨0⟩, ∅) = ∅ → Map(∅, ∅) = ∗` a weak equivalence. -/
theorem GammaObject.not_isLocal_empty :
    ¬ SimplicialPresheaf.IsLocal GammaObject.localizingMaps
      ((Functor.const FinPointed).obj emptySSet.{0}) := by
  rintro ⟨-, h⟩
  have hτ := h (initial.to (GammaObject.representable.obj (op (of 0))))
    ((MorphismProperty.sup_iff _ _ _).2 (Or.inr (MorphismProperty.ofHoms.mk ())))
  refine (isEmpty_of_weakEquivalences hτ ⟨fun m => ?_⟩).false
    (mappingSpaceVertexOfHom (initial.to _))
  exact PEmpty.elim (((homOfMappingSpaceVertex m).app (of 0)).app (op ⦋0⦌)
    (𝟙 (of 0) : of 0 ⟶ of 0))

/-- The generators `φ_{a,b}` and `x` are weak equivalences of the Rezk model structure. -/
theorem SimplicialPresheaf.rezkLocalizingMaps_le_localWeakEquivalences :
    SimplicialPresheaf.rezkLocalizingMaps ≤
      SimplicialPresheaf.localWeakEquivalences SimplicialPresheaf.rezkLocalizingMaps :=
  fun _ _ f hf _ hZ => hZ.2 f hf

/-- The empty Δ-space (the empty ∞-category) is local for Rezk's maps: it is injectively fibrant,
and `Map(s, ∅)` is `∅ → ∅` for every generator `s`, whose source and target are nonempty. -/
theorem SimplicialPresheaf.isLocal_empty_rezk :
    SimplicialPresheaf.IsLocal SimplicialPresheaf.rezkLocalizingMaps
      ((Functor.const SimplexCategoryᵒᵖ).obj emptySSet.{0}) := by
  refine ⟨fun A B i hi => ⟨fun {t _} _ => ?_⟩, fun A B s hs => ?_⟩
  · have hA : ∀ j, IsEmpty ((A.obj j) _⦋0⦌) := fun j => ⟨fun a => PEmpty.elim ((t.app j).app _ a)⟩
    have hB : ∀ j, IsEmpty ((B.obj j) _⦋0⦌) := fun j => isEmpty_of_weakEquivalences (hi.2 j) (hA j)
    let l : B ⟶ (Functor.const SimplexCategoryᵒᵖ).obj emptySSet.{0} :=
      { app j := toOfIsEmpty _ (hB j) _
        naturality j _ _ := hom_ext_of_isEmpty (hB j) _ _ }
    exact ⟨⟨{ l := l
              fac_left := NatTrans.ext (funext fun j => hom_ext_of_isEmpty (hA j) _ _)
              fac_right := terminal.hom_ext _ _ }⟩⟩
  · have hMap : ∀ {m : ℕ} {K : SSet.{0}} (k : K _⦋m⦌) {C : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
        (g : SimplicialPresheaf.discrete.obj K ⟶ C),
        IsEmpty ((SimplicialPresheaf.mappingSpace C
          ((Functor.const SimplexCategoryᵒᵖ).obj emptySSet.{0})) _⦋0⦌) :=
      fun k _ g => ⟨fun m => (isEmpty_hom_discrete k).false (g ≫ homOfMappingSpaceVertex m)⟩
    rcases (MorphismProperty.sup_iff _ _ _).1 hs with ⟨⟨a, b⟩⟩ | ⟨⟨⟩⟩
    · exact weakEquivalences_of_isEmpty _ (hMap (SSet.stdSimplex.const _ 0 (op ⦋0⦌)) (𝟙 _))
        (hMap (SSet.stdSimplex.const _ 0 (op ⦋0⦌)) (pushout.inl _ _))
    · exact weakEquivalences_of_isEmpty _ (hMap (SSet.stdSimplex.const _ 0 (op ⦋0⦌)) (𝟙 _))
        (hMap SSet.coherentIso.x₀ (𝟙 _))

/-- The cofibrations of the Rezk model structure, the injective ones, are exactly the
monomorphisms of Δ-spaces. -/
theorem SimplicialPresheaf.injectiveCofibrations_eq_monomorphisms :
    SimplicialPresheaf.injectiveCofibrations SimplexCategoryᵒᵖ =
      MorphismProperty.monomorphisms (SimplexCategoryᵒᵖ ⥤ SSet.{0}) := by
  ext A B f
  exact (NatTrans.mono_iff_mono_app f).symm

/-- `∅ → Y_[0]` is not a weak equivalence of the Rezk model structure: against the Rezk-local
empty Δ-space it gives `Map(Y_[0], ∅) = ∅ → Map(∅, ∅) = ∗`. -/
theorem SimplicialPresheaf.not_localWeakEquivalences_rezk_initial :
    ¬ SimplicialPresheaf.localWeakEquivalences SimplicialPresheaf.rezkLocalizingMaps
      (initial.to (SimplicialPresheaf.discrete.obj Δ[0])) := by
  intro h
  refine (isEmpty_of_weakEquivalences (h _ SimplicialPresheaf.isLocal_empty_rezk)
    ⟨fun m => ?_⟩).false (mappingSpaceVertexOfHom (initial.to _))
  exact (isEmpty_hom_discrete (SSet.stdSimplex.const _ 0 (op ⦋0⦌))).false
    (homOfMappingSpaceVertex m)

/-- The terminal Γ-space is local: it is injectively fibrant, and every `Map(s, ∗)` is a map
between terminal simplicial sets. -/
theorem GammaObject.isLocal_point :
    SimplicialPresheaf.IsLocal GammaObject.localizingMaps
      ((Functor.const FinPointed).obj (Δ[0] : SSet.{0})) := by
  refine ⟨injectiveFibrations_point FinPointed, fun A B s _ => ?_⟩
  have := isIso_of_isTerminal (isTerminal_mappingSpace_point B) (isTerminal_mappingSpace_point A)
    (SimplicialPresheaf.mappingSpacePrecomp s _)
  exact weakEquivalences_of_isIso _

/-- The empty Δ-space is fibrant in the Rezk model structure: a monomorphic Rezk-local weak
equivalence `A → B` with `A` empty has `Map(B, ∅) → Map(A, ∅) = ∗` a weak equivalence, so `B`
maps to `∅`. -/
theorem SimplicialPresheaf.localFibrations_empty_rezk :
    SimplicialPresheaf.localFibrations SimplicialPresheaf.rezkLocalizingMaps
      (terminal.from ((Functor.const SimplexCategoryᵒᵖ).obj emptySSet.{0})) := by
  intro A B i hi
  refine ⟨fun {t _} _ => ?_⟩
  have hA : ∀ j, IsEmpty ((A.obj j) _⦋0⦌) := fun j => ⟨fun a => PEmpty.elim ((t.app j).app _ a)⟩
  have hB : Nonempty ((SimplicialPresheaf.mappingSpace B
      ((Functor.const SimplexCategoryᵒᵖ).obj emptySSet.{0})) _⦋0⦌) := by
    by_contra hB
    exact (isEmpty_of_weakEquivalences (hi.2 _ SimplicialPresheaf.isLocal_empty_rezk)
      (not_nonempty_iff.mp hB)).false (mappingSpaceVertexOfHom t)
  exact ⟨⟨{ l := homOfMappingSpaceVertex hB.some
            fac_left := NatTrans.ext (funext fun j => hom_ext_of_isEmpty (hA j) _ _)
            fac_right := terminal.hom_ext _ _ }⟩⟩

/-- The constant empty Γ-space is not fibrant in the Γ-space model structure: `τ : ∅ → Y_⟨0⟩` is
a monomorphic local weak equivalence, and `Y_⟨0⟩` does not map to `∅`. -/
theorem GammaObject.not_localFibrations_empty :
    ¬ SimplicialPresheaf.localFibrations GammaObject.localizingMaps
      (terminal.from ((Functor.const FinPointed).obj emptySSet.{0})) := by
  intro h
  have hτ := GammaObject.localizingMaps_basepoint
  have hmono : SimplicialPresheaf.injectiveCofibrations FinPointed
      (initial.to (GammaObject.representable.obj (op (of 0)))) := fun j => by
    refine (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 fun x => ?_
    exact PEmpty.elim (((initial.to ((Functor.const FinPointed).obj emptySSet.{0})).app j).app n x)
  have := h _ ⟨hmono, GammaObject.localizingMaps_le_localWeakEquivalences _ hτ⟩
  have sq : CommSq (initial.to ((Functor.const FinPointed).obj emptySSet.{0}))
      (initial.to (GammaObject.representable.obj (op (of 0))))
      (terminal.from _) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact PEmpty.elim ((sq.lift.app (of 0)).app (op ⦋0⦌) (𝟙 (of 0) : of 0 ⟶ of 0))

/-- `∂⟨0⟩` is empty: every map out of `⟨0⟩` is active. -/
theorem FinPointed.boundary_zero : boundary (of 0) = ⊥ := by
  ext m f
  simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
  exact fun hf => hf fun i _ => by rcases i with _ | ⟨⟨_, ⟨⟩⟩⟩; rfl

/-- The identity of `⟨1⟩` is not in `∂⟨1⟩`. -/
theorem FinPointed.id_not_mem_boundary_one : 𝟙 (of 1) ∉ (boundary (of 1)).obj (of 1) :=
  fun h => h fun _ hi => hi

/-- `δ_1 : ⟨2⟩ → ⟨1⟩`, which sends `2` to `∗` but `1` to `1`, lies in `∂⟨2⟩`. -/
theorem FinPointed.proj_mem_boundary_two : proj 2 0 ∈ (boundary (of 2)).obj (of 1) :=
  fun h => Option.some_ne_none _ (h (some 1) rfl)

/-- The fold `φ_⟨ℓ⟩` is active for every `ℓ`: no point other than `∗` goes to `∗`. -/
theorem FinPointed.isActive_fold (l : ℕ) : IsActive (fold l) := fun i hi => by
  rcases i with _ | i
  · rfl
  · exact absurd hi (Option.some_ne_none _)

/-- Active is not injective: `φ_⟨2⟩` sends `1` and `2` both to `1`, yet it is active and so lies
outside `∂⟨2⟩`. -/
theorem FinPointed.fold_two_not_mem_boundary :
    fold 2 ∉ (boundary (of 2)).obj (of 1) ∧ ¬ Function.Injective (fold 2).hom.toFun :=
  ⟨fun h => h (FinPointed.isActive_fold 2), fun h =>
    absurd (h (show (fold 2).hom.toFun (some 0) = (fold 2).hom.toFun (some 1) from rfl))
      (by decide)⟩

/-- Identities are active. -/
theorem FinPointed.isActive_id (a : FinPointed) : IsActive (𝟙 a) := fun _ hi => hi

/-- Active maps are closed under composition. -/
theorem FinPointed.IsActive.comp {a b c : FinPointed} {f : a ⟶ b} {g : b ⟶ c}
    (hf : IsActive f) (hg : IsActive g) : IsActive (f ≫ g) := fun i hi => hf i (hg _ hi)

/-- The source's wording of active: the preimage of `∗` is exactly `{∗}`. -/
theorem FinPointed.isActive_iff_preimage {l m : ℕ} (f : of l ⟶ of m) :
    IsActive f ↔ f.hom.toFun ⁻¹' {none} = {none} := by
  refine ⟨fun h => Set.ext fun i => ⟨fun hi => h i hi, fun hi => ?_⟩, fun h i hi => ?_⟩
  · rw [Set.mem_singleton_iff.1 hi]
    exact f.hom.map_point
  · exact Set.mem_singleton_iff.1 (h ▸ (show i ∈ f.hom.toFun ⁻¹' {none} from hi))

/-- The source's second description of `∂⟨ℓ⟩`: `f` lies in it exactly when some `k ≠ ∗` goes
to `∗`. -/
theorem FinPointed.mem_boundary_iff {l m : ℕ} (f : of l ⟶ of m) :
    f ∈ (boundary (of l)).obj (of m) ↔ ∃ k : Fin l, f.hom.toFun (some k) = none := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ h => Option.some_ne_none _ (h _ hk)⟩
  by_contra hk
  exact h fun i hi => by
    rcases i with _ | i
    · rfl
    · exact absurd ⟨i, hi⟩ hk

/-- The identity `⟨1⟩ → ⟨1⟩` is indecomposable in the representable `Y_⟨1⟩`. -/
theorem GammaObject.isIndecomposable_id :
    GammaObject.IsIndecomposable (coyoneda.obj (op (of 1)))
      (𝟙 (of 1) : (coyoneda.obj (op (of 1))).obj (of 1)) := by
  intro m γ (y : of 1 ⟶ m) _ hy
  refine ⟨y, fun i hi => ?_, Category.id_comp y, hy⟩
  have hi' : γ.hom.toFun (y.hom.toFun i) = i := congrArg (fun f => f.hom.toFun i) hy
  have hp : γ.hom.toFun none = none := γ.hom.map_point
  rw [hi, hp] at hi'
  exact hi'.symm

/-- The zero map `⟨1⟩ → ⟨1⟩` is not indecomposable in `Y_⟨1⟩` (an empty fibre). -/
theorem GammaObject.not_isIndecomposable_zero :
    ¬ GammaObject.IsIndecomposable (coyoneda.obj (op (of 1)))
      (ofPartial (m := 1) (n := 1) (fun _ => none) : (coyoneda.obj (op (of 1))).obj (of 1)) := by
  intro h
  obtain ⟨δ, -, -, hδ⟩ := h (of 0) (zeroTo (of 1)) (ofPartial (m := 1) (n := 0) fun _ => none)
    (zeroTo_active _) (hom_ext' fun i => by rcases i with _ | i <;> rfl)
  have h1 : (zeroTo (of 1)).hom.toFun (δ.hom.toFun (some 0)) = some 0 :=
    congrArg (fun f => f.hom.toFun (some 0)) hδ
  generalize δ.hom.toFun (some 0) = o at h1
  rcases o with _ | ⟨⟨_, ⟨⟩⟩⟩
  exact Option.some_ne_none _ h1.symm

/-- `δ_1 : ⟨2⟩ → ⟨1⟩` is indecomposable in `Y_⟨2⟩` (one component over `1`, one discarded);
an inert `γ` would split it. -/
theorem GammaObject.isIndecomposable_proj :
    GammaObject.IsIndecomposable (coyoneda.obj (op (of 2)))
      (proj 2 0 : (coyoneda.obj (op (of 2))).obj (of 1)) := by
  intro m γ (y : of 2 ⟶ m) hγ hy
  have hy' : ∀ i, γ.hom.toFun (y.hom.toFun i) = (proj 2 0).hom.toFun i :=
    fun i => congrArg (fun f => f.hom.toFun i) hy
  have hp : γ.hom.toFun none = none := γ.hom.map_point
  have h0 : γ.hom.toFun (y.hom.toFun (some 0)) = some 0 := hy' (some 0)
  have h1 : y.hom.toFun (some 1) = none := hγ _ (hy' (some 1))
  refine ⟨ofPartial (m := 1) (n := m) fun _ => y.hom.toFun (some 0), fun i hi => ?_, ?_, ?_⟩
  · rcases i with _ | i
    · rfl
    · change y.hom.toFun (some 0) = none at hi
      rw [hi, hp] at h0
      exact absurd h0.symm (Option.some_ne_none _)
  · exact hom_ext' fun i => by
      rcases i with _ | i
      · exact y.hom.map_point.symm
      · fin_cases i
        · rfl
        · exact h1.symm
  · exact hom_ext' fun i => by
      rcases i with _ | i
      · exact hp
      · exact h0.trans (congrArg some (Subsingleton.elim 0 i))

/-- In the terminal Γ-set (the empty bordism at every level), indecomposables live only at `⟨0⟩`.
-/
theorem GammaObject.eq_zero_of_isIndecomposable_point {l : FinPointed} (g : pt.obj l)
    (hg : GammaObject.IsIndecomposable pt g) : l = of 0 := by
  obtain ⟨δ, -, -, hδ⟩ := hg (of 0) (zeroTo l) PUnit.unit (zeroTo_active l) rfl
  by_contra hl
  have hpos : 0 < (show ℕ from l) := Nat.pos_of_ne_zero hl
  have h1 : (zeroTo l).hom.toFun (δ.hom.toFun (some ⟨0, hpos⟩)) = some ⟨0, hpos⟩ :=
    congrArg (fun f => f.hom.toFun (some ⟨0, hpos⟩)) hδ
  generalize δ.hom.toFun (some ⟨0, hpos⟩) = o at h1
  rcases o with _ | ⟨⟨_, ⟨⟩⟩⟩
  exact Option.some_ne_none _ h1.symm

/-- The point of the terminal Γ-set at `⟨0⟩` is indecomposable. -/
theorem GammaObject.isIndecomposable_point_zero :
    GammaObject.IsIndecomposable pt (k := of 0) PUnit.unit :=
  fun m _ _ _ _ => ⟨zeroTo m, zeroTo_active m, rfl, hom_from_zero_ext _ _⟩

/-- The terminal Γ-set has the modified Eilenberg–Zilber property: every element is the image of
the point at `⟨0⟩`, uniquely. -/
theorem GammaObject.hasModifiedEilenbergZilber_point :
    GammaObject.HasModifiedEilenbergZilber pt := by
  intro k x
  refine ⟨of 0, zeroTo k, PUnit.unit, zeroTo_active k, isIndecomposable_point_zero, rfl, ?_⟩
  intro l' σ' g' _ hg' _
  obtain rfl := eq_zero_of_isIndecomposable_point g' hg'
  exact ⟨Iso.refl _, rfl, hom_from_zero_ext _ _, fun δ' _ => Iso.ext (hom_from_zero_ext _ _)⟩

/-- The empty Γ-set has the modified Eilenberg–Zilber property (vacuously). -/
theorem GammaObject.hasModifiedEilenbergZilber_empty :
    GammaObject.HasModifiedEilenbergZilber ((Functor.const FinPointed).obj PEmpty.{1}) :=
  fun _ x => PEmpty.elim x

/-- `Sym² Y_⟨1⟩ = Y_⟨2⟩ / Σ₂` lacks the modified Eilenberg–Zilber property: `Σ₂` fixes the
indecomposable `{1, 2}`, so the isomorphism `δ` of the decomposition is not unique (the action of
`Σ_k` on indecomposables is not free). -/
theorem GammaObject.not_hasModifiedEilenbergZilber_sym2Y1 :
    ¬ GammaObject.HasModifiedEilenbergZilber sym2Y1 := by
  intro h
  obtain ⟨l, σ, g, -, -, -, huniq⟩ := h (of 2) s(some 0, some 1)
  obtain ⟨δ, hδ, -, hδu⟩ := huniq (of 2) (𝟙 _) s(some 0, some 1) (fun _ hi => hi)
    isIndecomposable_sym2Y1 (Functor.map_id_apply _ _ _)
  have hsw : swap2 ≫ swap2 = 𝟙 (of 2) := hom_ext' fun i => by
    rcases i with _ | i
    · rfl
    · fin_cases i <;> rfl
  have e := hδu ({ hom := swap2, inv := swap2 } ≪≫ δ) (by
    refine Eq.trans ?_ hδ
    change Sym2.map (swap2 ≫ δ.hom).hom.toFun s(some 0, some 1) =
      Sym2.map δ.hom.hom.toFun s(some 0, some 1)
    rw [Sym2.map_mk, Sym2.map_mk]
    exact Sym2.eq_swap)
  have h2 : swap2 = 𝟙 (of 2) := by
    rw [← cancel_mono δ.hom, Category.id_comp]
    exact congrArg Iso.hom e
  exact absurd (congrArg (fun f => f.hom.toFun (some 0)) h2) (by decide)

/-- `Δ^{×0}` has a single object. -/
theorem Multisimplex.subsingleton_zero : Subsingleton (Multisimplex 0) :=
  ⟨fun _ _ => funext fun i => i.elim0⟩

/-- `Δ^{×1}` is not discrete: there is a map `([1]) → ([0])`. -/
theorem Multisimplex.nonempty_hom_one :
    Nonempty ((fun _ => ⦋1⦌ : Multisimplex 1) ⟶ fun _ => ⦋0⦌) :=
  ⟨fun _ => SimplexCategory.const _ _ 0⟩

/-- The objects of `Δ^{×d}` are the `d`-tuples `([m₁], …, [m_d])` of natural numbers: sending a
multisimplex to the tuple of its lengths is a bijection. -/
theorem Multisimplex.bijective_len (d : ℕ) :
    Function.Bijective fun (m : Multisimplex d) (i : Fin d) => (m i).len :=
  ⟨fun _ _ h => funext fun i => SimplexCategory.ext (congrFun h i),
    fun a => ⟨fun i => SimplexCategory.mk (a i), rfl⟩⟩

/-- In `Δ^{×2}` the two directions are independent: there is a map `([0], [1]) → ([1], [0])`
which is the inclusion of a vertex in the first direction and the collapse of the edge in the
second. -/
theorem Multisimplex.exists_hom_two :
    ∃ f : (![⦋0⦌, ⦋1⦌] : Multisimplex 2) ⟶ ![⦋1⦌, ⦋0⦌],
      f 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ∧ f 1 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 :=
  ⟨fun i => Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (fun j => Fin.cases (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (fun k => k.elim0) j) i, rfl, rfl⟩

/-- The maps of `Δ^{×d}` are the `d`-tuples of simplicial operators, one in each direction: taking
a map to the tuple of its components is a bijection onto all such tuples, and the identity and the
composition are formed direction by direction. -/
theorem Multisimplex.hom_componentwise {d : ℕ} (m n p : Multisimplex d) :
    Function.Bijective (fun (f : m ⟶ n) (i : Fin d) => (f i : m i ⟶ n i)) ∧
      (∀ i, (𝟙 m : m ⟶ m) i = 𝟙 (m i)) ∧
      ∀ (f : m ⟶ n) (g : n ⟶ p) (i : Fin d), (f ≫ g) i = f i ≫ g i :=
  ⟨Function.bijective_id, fun _ => rfl, fun _ _ _ => rfl⟩

/-- There are exactly three maps `[1] → [1]` in `Δ`: the two constant maps and the identity. -/
theorem Multisimplex.natCard_hom_one_one : Nat.card ((⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) = 3 := by
  have e : (Fin 2 →o Fin 2) ≃ {p : Fin 2 × Fin 2 // p.1 ≤ p.2} :=
    { toFun := fun f => ⟨(f 0, f 1), f.monotone (Fin.zero_le _)⟩
      invFun := fun p => ⟨![p.1.1, p.1.2], fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact le_rfl
        · exact p.2
        · exact absurd hij (by decide)
        · exact le_rfl⟩
      left_inv := fun f => OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun p => rfl }
  rw [Nat.card_congr SimplexCategory.homEquivOrderHom]
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card]; rfl)

/-- A count of maps in `Δ × Δ`: there are exactly `3 · 3 = 9` maps `([1], [1]) → ([1], [1])`. With
identities as the only maps the count would be `1`, and with the maps of one direction only it
would be `3`. -/
theorem Multisimplex.natCard_hom_two :
    Nat.card ((![⦋1⦌, ⦋1⦌] : Multisimplex 2) ⟶ ![⦋1⦌, ⦋1⦌]) = 9 := by
  have e : ((![⦋1⦌, ⦋1⦌] : Multisimplex 2) ⟶ ![⦋1⦌, ⦋1⦌]) ≃
      (((⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) × ((⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌)) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p i => Fin.cases p.1 (fun j => Fin.cases p.2 (fun k => k.elim0) j) i
      left_inv := fun f => funext fun i => by fin_cases i <;> rfl
      right_inv := fun p => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Multisimplex.natCard_hom_one_one]

/-- In `Δ^{×0}` the only map is the identity of the single object. -/
theorem Multisimplex.hom_zero_eq_id (m : Multisimplex 0) (f : m ⟶ m) : f = 𝟙 m :=
  funext fun i => i.elim0

end CategoryTheory

namespace CategoryTheory

/-- `φ_⟨1⟩ = id`. -/
theorem FinPointed.fold_one : FinPointed.fold 1 = 𝟙 (FinPointed.of 1) :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    rcases o with _ | i
    · rfl
    · rw [Fin.fin_one_eq_zero i]
      rfl))

end CategoryTheory

namespace CategoryTheory

/-- Dictionary: the local objects for Rezk's maps are those for the maps `φ_{a,b}` and the
section `Y[0] → E` of `x : E → Y[0]` at the vertex `x₀`, the inclusion of a vertex that is also
used as the completeness map (two-out-of-three for the retraction `Map(E, Z) → Map(Y[0], Z)`). -/
theorem SimplicialPresheaf.isLocal_rezkLocalizingMaps_iff_section
    (Z : SimplexCategoryᵒᵖ ⥤ SSet.{0}) :
    SimplicialPresheaf.IsLocal SimplicialPresheaf.rezkLocalizingMaps Z ↔
      SimplicialPresheaf.IsLocal
        (MorphismProperty.ofHoms
            (fun p : ℕ × ℕ => SimplicialPresheaf.deltaSegalLocalizer p.1 p.2) ⊔
          MorphismProperty.ofHoms fun _ : Unit =>
            SimplicialPresheaf.discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀)) Z := by
  have hab : SimplicialPresheaf.mappingSpacePrecomp
        (SimplicialPresheaf.discrete.map
          (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso)) Z ≫
      SimplicialPresheaf.mappingSpacePrecomp
        (SimplicialPresheaf.discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀)) Z =
      𝟙 _ := by
    rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, ← Functor.map_comp,
      SSet.stdSimplex.isTerminalObj₀.hom_ext
        (SSet.yonedaEquiv.symm SSet.coherentIso.x₀ ≫
          SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso) (𝟙 _),
      Functor.map_id, SSet.KanHomotopy.mappingSpacePrecomp_id]
  constructor
  · refine fun hZ => ⟨hZ.1, fun A B s hs => ?_⟩
    rcases hs with hs | hs
    · exact hZ.2 s (Or.inl hs)
    · rcases hs with ⟨⟩
      exact SSet.KanHomotopy.weakEquivalences_of_retraction _ _ hab (hZ.2 _ (Or.inr ⟨()⟩))
  · refine fun hZ => ⟨hZ.1, fun A B s hs => ?_⟩
    rcases hs with hs | hs
    · exact hZ.2 s (Or.inl hs)
    · rcases hs with ⟨⟩
      exact SSet.KanHomotopy.weakEquivalences_of_section _ _ hab (hZ.2 _ (Or.inr ⟨()⟩))

/-- Dictionary, for the weak equivalences: the local weak equivalences of `rezkLocalizingMaps`
are those of the maps `φ_{a,b}` and the section `Y[0] → E` of `x`. -/
theorem SimplicialPresheaf.localWeakEquivalences_rezk_eq_section :
    SimplicialPresheaf.localWeakEquivalences SimplicialPresheaf.rezkLocalizingMaps =
      SimplicialPresheaf.localWeakEquivalences
        (MorphismProperty.ofHoms
            (fun p : ℕ × ℕ => SimplicialPresheaf.deltaSegalLocalizer p.1 p.2) ⊔
          MorphismProperty.ofHoms fun _ : Unit =>
            SimplicialPresheaf.discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀)) := by
  ext _ _ f
  exact forall_congr' fun Z =>
    imp_congr_left (SimplicialPresheaf.isLocal_rezkLocalizingMaps_iff_section Z)

/-- Dictionary, for the fibrations: the local fibrations of `rezkLocalizingMaps` are those of the
maps `φ_{a,b}` and the section `Y[0] → E` of `x`. -/
theorem SimplicialPresheaf.localFibrations_rezk_eq_section :
    SimplicialPresheaf.localFibrations SimplicialPresheaf.rezkLocalizingMaps =
      SimplicialPresheaf.localFibrations
        (MorphismProperty.ofHoms
            (fun p : ℕ × ℕ => SimplicialPresheaf.deltaSegalLocalizer p.1 p.2) ⊔
          MorphismProperty.ofHoms fun _ : Unit =>
            SimplicialPresheaf.discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀)) :=
  congrArg (fun W => (SimplicialPresheaf.injectiveCofibrations SimplexCategoryᵒᵖ ⊓ W).rlp)
    SimplicialPresheaf.localWeakEquivalences_rezk_eq_section

end CategoryTheory

namespace GammaSegalSanity

/-- The two vertices of the nerve of the walking isomorphism are different. -/
theorem x₀_ne_x₁ : SSet.coherentIso.x₀.{0} ≠ SSet.coherentIso.x₁ := fun h01 =>
  Bool.false_ne_true (congrArg WalkingIso.equivBool
    (congrArg (fun σ : ComposableArrows WalkingIso.{0} 0 => σ.obj 0) h01 :
      WalkingIso.zero.{0} = WalkingIso.one))

/-- A simplicial set has a loop made of two distinct edges. -/
def HasTwoCycle (H : SSet.{0}) : Prop :=
  ∃ e e' : H _⦋1⦌, e ≠ e' ∧ H.δ 1 e = H.δ 0 e' ∧ H.δ 0 e = H.δ 1 e'

/-- The nerve of the walking isomorphism has a loop made of two distinct edges: the
isomorphism and its inverse. -/
theorem hasTwoCycle_coherentIso : HasTwoCycle SSet.coherentIso.{0} :=
  ⟨SSet.coherentIso.hom.edge, SSet.coherentIso.inv.edge, fun h => x₀_ne_x₁
      (SSet.coherentIso.hom.src_eq.symm.trans
        ((congrArg (SSet.coherentIso.{0}.δ 1) h).trans SSet.coherentIso.inv.src_eq)),
    SSet.coherentIso.hom.src_eq.trans SSet.coherentIso.inv.tgt_eq.symm,
    SSet.coherentIso.hom.tgt_eq.trans SSet.coherentIso.inv.src_eq.symm⟩

/-- A standard simplex has no loop made of two distinct edges: a loop of two edges in it
consists of one degenerate edge twice. -/
theorem not_hasTwoCycle_stdSimplex (n : ℕ) : ¬ HasTwoCycle (Δ[n] : SSet.{0}) := by
  rintro ⟨e, e', hne, h1, h0⟩
  have a1 : e 0 = e' 1 := congrArg (fun v : (Δ[n] : SSet.{0}) _⦋0⦌ => v 0) h1
  have a0 : e 1 = e' 0 := congrArg (fun v : (Δ[n] : SSet.{0}) _⦋0⦌ => v 0) h0
  have m : e 0 ≤ e 1 := SSet.stdSimplex.monotone_apply e (by decide)
  have m' : e' 0 ≤ e' 1 := SSet.stdSimplex.monotone_apply e' (by decide)
  have c : e 0 = e 1 := le_antisymm m (a0 ▸ a1 ▸ m')
  refine hne (SSet.stdSimplex.ext _ _ fun i => ?_)
  fin_cases i
  · exact c.trans a0
  · exact c.symm.trans a1

end GammaSegalSanity

namespace CategoryTheory

/-- The direction of the completeness map is part of the set: the vertex `x₀ : Y_[0] → N(J)`,
a section of `x : N(J) → Y_[0]`, is not one of Rezk's maps, although localising at it gives the
same local objects. Its target `N(J)` has a loop of two distinct edges, which no `Y_[a+b]` has,
and its source `Y_[0]` has one vertex, while `N(J)` has two. -/
theorem SimplicialPresheaf.not_rezkLocalizingMaps_section :
    ¬ SimplicialPresheaf.rezkLocalizingMaps
      (SimplicialPresheaf.discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀)) := by
  intro h
  rcases (MorphismProperty.sup_iff _ _ _).1 h with h | h
  · obtain ⟨⟨a, b⟩, hab⟩ := (MorphismProperty.ofHoms_iff _ _).1 h
    have hobj : SimplicialPresheaf.discrete.obj SSet.coherentIso.{0} =
        SimplicialPresheaf.discrete.obj Δ[a + b] := congrArg Comma.right hab
    have hP := congrArg (fun F : SimplexCategoryᵒᵖ ⥤ SSet.{0} =>
      HasTwoCycle (F ⋙ (evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌))) hobj
    exact not_hasTwoCycle_stdSimplex (a + b) (hP.mp hasTwoCycle_coherentIso)
  · obtain ⟨_, hx⟩ := (MorphismProperty.ofHoms_iff _ _).1 h
    have hobj : SimplicialPresheaf.discrete.obj (Δ[0] : SSet.{0}) =
        SimplicialPresheaf.discrete.obj SSet.coherentIso.{0} := congrArg Comma.left hx
    have hP := congrArg (fun F : SimplexCategoryᵒᵖ ⥤ SSet.{0} =>
      ∀ v w : (F.obj (op ⦋0⦌)).obj (op ⦋0⦌), v = w) hobj
    exact x₀_ne_x₁ (hP.mp (fun v w => SSet.stdSimplex.ext _ _ fun i =>
      Subsingleton.elim (α := Fin 1) _ _) SSet.coherentIso.x₀ SSet.coherentIso.x₁)

end CategoryTheory

namespace CategoryTheory

/-- Catalogue: qt-def-complete-segal-space-model-structure. -/
theorem SimplicialPresheaf.mappingSpacePrecomp_x₀_iff (Z : SimplexCategoryᵒᵖ ⥤ SSet.{0}) :
    SSet.weakEquivalences
        (mappingSpacePrecomp (discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀)) Z) ↔
      SSet.weakEquivalences
        (mappingSpacePrecomp (discrete.map (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso))
          Z) := by
  have hab : mappingSpacePrecomp
        (discrete.map (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso)) Z ≫
      mappingSpacePrecomp (discrete.map (SSet.yonedaEquiv.symm SSet.coherentIso.x₀)) Z = 𝟙 _ := by
    rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, ← Functor.map_comp,
      SSet.stdSimplex.isTerminalObj₀.hom_ext
        (SSet.yonedaEquiv.symm SSet.coherentIso.x₀ ≫
          SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso) (𝟙 _),
      Functor.map_id, SSet.KanHomotopy.mappingSpacePrecomp_id]
  exact ⟨SSet.KanHomotopy.weakEquivalences_of_section _ _ hab,
    SSet.KanHomotopy.weakEquivalences_of_retraction _ _ hab⟩

/-- The terminal Δ-space, constant at the point (a nonempty, sound local object, beside the empty
one), is local for Rezk's maps: it is injectively fibrant, and every `Map(s, ∗)` is a map between
terminal simplicial sets.
Catalogue: qt-def-complete-segal-space-model-structure. -/
theorem SimplicialPresheaf.isLocal_point_rezk :
    SimplicialPresheaf.IsLocal SimplicialPresheaf.rezkLocalizingMaps
      ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{0})) := by
  refine ⟨injectiveFibrations_point SimplexCategoryᵒᵖ, fun A B s _ => ?_⟩
  have := isIso_of_isTerminal (isTerminal_mappingSpace_point B) (isTerminal_mappingSpace_point A)
    (SimplicialPresheaf.mappingSpacePrecomp s _)
  exact weakEquivalences_of_isIso _

end CategoryTheory

namespace CategoryTheory

open DiscretePresheaf

/-- Among the levelwise discrete Δ-spaces, the local objects of Rezk's maps are cut out by two
conditions on the simplicial set `K`: its simplices compose uniquely (an `a`-simplex and a
`b`-simplex, the last vertex of the first being the first vertex of the second, are the two ends
of exactly one `(a + b)`-simplex), and every map from the nerve of the walking isomorphism to `K`
factors through the point, in exactly one way. -/
theorem SimplicialPresheaf.isLocal_rezkLocalizingMaps_discrete_iff (K : SSet.{0}) :
    SimplicialPresheaf.IsLocal SimplicialPresheaf.rezkLocalizingMaps
        (SimplicialPresheaf.discrete.obj K) ↔
      (∀ (a b : ℕ) (p : K _⦋a⦌) (q : K _⦋b⦌),
        K.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op p =
          K.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op q →
        ∃! z : K _⦋a + b⦌, K.map (SimplexCategory.subinterval 0 a (by omega)).op z = p ∧
          K.map (SimplexCategory.subinterval a b le_rfl).op z = q) ∧
        Function.Bijective fun v : Δ[0] ⟶ K =>
          SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫ v := by
  constructor
  · intro hZ
    have key : ∀ ⦃A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B),
        SimplicialPresheaf.rezkLocalizingMaps s →
        Function.Bijective fun ψ : B ⟶ K ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ :=
      fun A B s hs => (weakEquivalences_mappingSpacePrecomp_iff s K).1 (hZ.2 s hs)
    exact ⟨fun a b => (bijective_comp_deltaSegalLocalizer_iff K a b).1
        (key _ (SimplicialPresheaf.rezkLocalizingMaps_segal a b)),
      (bijective_whiskerRight_comp_iff _ _).1
        (key _ SimplicialPresheaf.rezkLocalizingMaps_completeness)⟩
  · rintro ⟨hseg, hcomp⟩
    refine ⟨injectiveFibrations_disc _, fun A B s hs =>
      (weakEquivalences_mappingSpacePrecomp_iff s K).2 ?_⟩
    rcases hs with ⟨⟨a, b⟩⟩ | ⟨⟨⟩⟩
    · exact (bijective_comp_deltaSegalLocalizer_iff K a b).2 (hseg a b)
    · exact (bijective_whiskerRight_comp_iff _ _).2 hcomp

/-- Example: the nerve of a partial order (its chains `x₀ ≤ ⋯ ≤ xₙ`), made a levelwise discrete
Δ-space, is local for Rezk's maps: chains compose, and an isomorphism of a partial order is an
identity. -/
theorem SimplicialPresheaf.isLocal_rezk_nerve (P : Type) [PartialOrder P] :
    SimplicialPresheaf.IsLocal SimplicialPresheaf.rezkLocalizingMaps
      (SimplicialPresheaf.discrete.obj (relNerve fun x y : P => x ≤ y)) :=
  (SimplicialPresheaf.isLocal_rezkLocalizingMaps_discrete_iff _).2
    ⟨relNerve_existsUnique_filler fun _ _ _ => le_trans,
      bijective_from_coherentIso_comp_relNerve fun _ _ => le_antisymm⟩

/-- Non-example, for the completeness map: the nerve of the groupoid with two objects and exactly
one morphism between any two of them (the chains of the relation on the truth values that always
holds) is not local for Rezk's maps, although it is injectively fibrant and its simplices
compose uniquely: the nerve of the walking isomorphism maps to it without being constant. -/
theorem SimplicialPresheaf.not_isLocal_rezk_chaotic :
    ¬ SimplicialPresheaf.IsLocal SimplicialPresheaf.rezkLocalizingMaps
      (SimplicialPresheaf.discrete.obj (relNerve fun _ _ : Bool => True)) := fun h =>
  not_bijective_from_coherentIso_comp_relNerve_top
    ((SimplicialPresheaf.isLocal_rezkLocalizingMaps_discrete_iff _).1 h).2

/-- Non-example, for the Segal maps: the union of the two edges `0 → 1` and `1 → 2` of the
triangle (the chains of the relation `i ≤ j ≤ i + 1` on `{0, 1, 2}`) is not local for Rezk's
maps, although it is injectively fibrant and every map from the nerve of the walking isomorphism
to it is constant: the two edges have no composite. -/
theorem SimplicialPresheaf.not_isLocal_rezk_steps :
    ¬ SimplicialPresheaf.IsLocal SimplicialPresheaf.rezkLocalizingMaps
      (SimplicialPresheaf.discrete.obj (relNerve stepRel)) := fun h =>
  not_relNerve_stepRel_filler
    (((SimplicialPresheaf.isLocal_rezkLocalizingMaps_discrete_iff _).1 h).1 1 1)

end CategoryTheory

namespace CategoryTheory

open DiscretePresheaf

/-- For a simplicial set `K`, made a levelwise discrete Δ-space, Segal's special Δ-condition
says that the simplices of `K` compose uniquely: an `a`-simplex and a `b`-simplex, the last
vertex of the first being the first vertex of the second, are the first `a` steps and the last
`b` steps of exactly one `(a + b)`-simplex. Whatever fibrant replacement is chosen, its Segal
maps are weak equivalences exactly when those of `K` are bijections. -/
theorem SimplicialPresheaf.isSegalSpecial_discrete_iff (K : SSet.{0}) :
    SimplicialPresheaf.IsSegalSpecial (SimplicialPresheaf.discrete.obj K) ↔
      ∀ (a b : ℕ) (p : K _⦋a⦌) (q : K _⦋b⦌),
        K.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op p =
          K.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op q →
        ∃! z : K _⦋a + b⦌, K.map (SimplexCategory.subinterval 0 a (by omega)).op z = p ∧
          K.map (SimplexCategory.subinterval a b le_rfl).op z = q := by
  constructor
  · rintro ⟨R, j, hj, -, hs⟩ a b p q hpq
    exact existsUnique_of_weakEquivalences_pullback_lift K _ _ _ _ j hj _ (hs a b) p q hpq
  · intro h
    refine SimplicialPresheaf.isSegalSpecial_of_fibrant _ (injectiveFibrations_disc K)
      fun a b => ?_
    have : IsIso (SimplicialPresheaf.deltaSegalMap (SimplicialPresheaf.discrete.obj K) a b) :=
      isIso_pullback_lift_of_existsUnique K _ _ _ _ _ (h a b)
    exact DiscretePresheaf.weakEquivalences_of_isIso _

/-- Example: the nerve of a preorder (its chains `x₀ ≤ ⋯ ≤ xₙ`), made a levelwise discrete
Δ-space, satisfies Segal's special Δ-condition: two chains, the second starting where the first
ends, are the two ends of exactly one chain. -/
theorem SimplicialPresheaf.isSegalSpecial_nerve (P : Type) [Preorder P] :
    SimplicialPresheaf.IsSegalSpecial
      (SimplicialPresheaf.discrete.obj (relNerve fun x y : P => x ≤ y)) :=
  (SimplicialPresheaf.isSegalSpecial_discrete_iff _).2
    (relNerve_existsUnique_filler fun _ _ _ => le_trans)

/-- Example: the nerve of the groupoid with two objects and exactly one morphism between any two
of them satisfies Segal's special Δ-condition. It is not local for Rezk's maps: the condition
does not ask for completeness. -/
theorem SimplicialPresheaf.isSegalSpecial_chaotic :
    SimplicialPresheaf.IsSegalSpecial
      (SimplicialPresheaf.discrete.obj (relNerve fun _ _ : Bool => True)) :=
  (SimplicialPresheaf.isSegalSpecial_discrete_iff _).2
    (relNerve_existsUnique_filler fun _ _ _ _ _ => trivial)

/-- Non-example: the union of the two edges `0 → 1` and `1 → 2` of the triangle (the chains of
the relation `i ≤ j ≤ i + 1` on `{0, 1, 2}`) does not satisfy Segal's special Δ-condition: the
two edges have no composite. -/
theorem SimplicialPresheaf.not_isSegalSpecial_steps :
    ¬ SimplicialPresheaf.IsSegalSpecial
      (SimplicialPresheaf.discrete.obj (relNerve stepRel)) := fun h =>
  not_relNerve_stepRel_filler ((SimplicialPresheaf.isSegalSpecial_discrete_iff _).1 h 1 1)

/-- Non-example: the horn `Λ[2, 1]`, made a levelwise discrete Δ-space, does not satisfy Segal's
special Δ-condition: its edges `0 → 1` and `1 → 2` have no composite. -/
theorem SimplicialPresheaf.not_isSegalSpecial_discrete_horn :
    ¬ SimplicialPresheaf.IsSegalSpecial (SimplicialPresheaf.discrete.obj (Λ[2, 1] : SSet)) := by
  intro h
  obtain ⟨σ, ⟨h₀, h₁⟩, -⟩ := (SimplicialPresheaf.isSegalSpecial_discrete_iff _).1 h 1 1
    hornEdge₀₁ hornEdge₁₂ rfl
  exact horn₂₁_no_filler σ h₀ h₁

/-- **Segal's special Δ-spaces are the local objects of the maps `φ_{a,b}`**, on levelwise
discrete Δ-spaces: a simplicial set, made a levelwise discrete Δ-space, is local for all the
maps `φ_{a,b} : Y_[a] ⊔_{Y_[0]} Y_[b] → Y_[a+b]` exactly when it satisfies Segal's special
Δ-condition. -/
theorem SimplicialPresheaf.isLocal_deltaSegalLocalizer_discrete_iff_isSegalSpecial
    (K : SSet.{0}) :
    SimplicialPresheaf.IsLocal
        (MorphismProperty.ofHoms fun p : ℕ × ℕ =>
          SimplicialPresheaf.deltaSegalLocalizer p.1 p.2)
        (SimplicialPresheaf.discrete.obj K) ↔
      SimplicialPresheaf.IsSegalSpecial (SimplicialPresheaf.discrete.obj K) := by
  rw [SimplicialPresheaf.isSegalSpecial_discrete_iff]
  constructor
  · intro hZ a b
    exact (bijective_comp_deltaSegalLocalizer_iff K a b).1
      ((weakEquivalences_mappingSpacePrecomp_iff _ K).1 (hZ.2 _ ⟨((a, b) : ℕ × ℕ)⟩))
  · intro h
    refine ⟨injectiveFibrations_disc _, fun A B s hs => ?_⟩
    rcases hs with ⟨⟨a, b⟩⟩
    exact (weakEquivalences_mappingSpacePrecomp_iff _ K).2
      ((bijective_comp_deltaSegalLocalizer_iff K a b).2 (h a b))

end CategoryTheory

namespace GammaSegalSanity

/-- The pushforward `f_* : Mᵃ → Mᵇ` of families in a commutative monoid along a pointed
map `f : ⟨a⟩ → ⟨b⟩`: the entry at `j` is the sum of the entries at the points sent to `j`; the
entries at the points sent to the basepoint are dropped. -/
def monoidPush (M : Type) [AddCommMonoid M] {a b : FinPointed} (f : a ⟶ b) (x : Fin a → M) :
    Fin b → M :=
  fun j => ∑ i, if f.hom.toFun (some i) = some j then x i else 0

/-- The pushforward along the identity is the identity. -/
theorem monoidPush_id (M : Type) [AddCommMonoid M] (a : FinPointed) (x : Fin a → M) :
    monoidPush M (𝟙 a) x = x := by
  funext j
  change (∑ i, if some i = some j then x i else 0) = x j
  simp only [Option.some.injEq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The pushforward along a composite is the composite of the pushforwards. -/
theorem monoidPush_comp (M : Type) [AddCommMonoid M] {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c)
    (x : Fin a → M) : monoidPush M (f ≫ g) x = monoidPush M g (monoidPush M f x) := by
  funext k
  change (∑ i, if g.hom.toFun (f.hom.toFun (some i)) = some k then x i else 0) =
    ∑ j, if g.hom.toFun (some j) = some k then
      (∑ i, if f.hom.toFun (some i) = some j then x i else 0) else 0
  have h1 : ∀ j : Fin b, (if g.hom.toFun (some j) = some k then
      (∑ i, if f.hom.toFun (some i) = some j then x i else 0) else 0) =
      ∑ i, (if g.hom.toFun (some j) = some k then
        (if f.hom.toFun (some i) = some j then x i else 0) else 0) := by
    intro j
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hf : f.hom.toFun (some i) with _ | j0
  · have hg : g.hom.toFun none = none := g.hom.map_point
    simp [hg]
  · rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

/-- Example: the Γ-set of a commutative monoid `M`. Its value at `⟨n⟩` is `Mⁿ`, and a pointed map
acts by summing over its fibres. -/
def monoidGammaSet (M : Type) [AddCommMonoid M] : GammaObject Type where
  obj n := Fin n → M
  map f := ↾(monoidPush M f)
  map_id a := by
    ext x : 3
    exact monoidPush_id M a x
  map_comp f g := by
    ext x : 3
    exact monoidPush_comp M f g x

end GammaSegalSanity

namespace CategoryTheory

/-- Value: there are infinitely many objects, one pointed set `⟨n⟩` for each natural number. -/
theorem FinPointed.infinite_objects : Infinite FinPointed :=
  inferInstanceAs (Infinite ℕ)

/-- Value: there are only countably many objects, every one of them being a finite set `⟨n⟩`;
the pointed sets of arbitrary subsets of `ℕ` would be uncountably many. -/
theorem FinPointed.countable_objects : Countable FinPointed :=
  inferInstanceAs (Countable ℕ)

/-- Value: `⟨n⟩` has `n + 1` points, the basepoint included: they are the maps `⟨1⟩ → ⟨n⟩`. -/
theorem FinPointed.card_hom_one_of (n : ℕ) : Nat.card (of 1 ⟶ of n) = n + 1 := by
  have e : (of 1 ⟶ of n) ≃ Option (Fin n) :=
    { toFun := fun f => f.hom.toFun (some 0)
      invFun := fun x => ofPartial fun _ => x
      left_inv := fun f => hom_ext' fun i => by
        rcases i with _ | i
        · exact f.hom.map_point.symm
        · rw [Fin.fin_one_eq_zero i]
          rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

/-- Value: the pointed map of the inclusion `some` is the identity of `⟨n⟩`. -/
theorem FinPointed.ofPartial_some_eq_id (n : ℕ) :
    ofPartial (some : Fin n → Option (Fin n)) = 𝟙 (of n) :=
  hom_ext' fun i => by cases i <;> rfl

/-- Property: the pointed maps of partial maps compose as the partial maps do. -/
theorem FinPointed.ofPartial_comp_ofPartial {l m n : ℕ} (f : Fin l → Option (Fin m))
    (g : Fin m → Option (Fin n)) :
    ofPartial f ≫ ofPartial g = ofPartial fun i => (f i).bind g :=
  hom_ext' fun i => by cases i <;> rfl

/-- Property: every map `⟨m⟩ → ⟨n⟩` is the pointed map of its restriction to the points other
than the basepoint. -/
theorem FinPointed.eq_ofPartial_restrict {m n : ℕ} (f : of m ⟶ of n) :
    f = ofPartial fun i => f.hom.toFun (some i) :=
  hom_ext' fun i => by
    cases i
    · exact f.hom.map_point
    · rfl

/-- Value: `δ_0 : ⟨1⟩ → ⟨1⟩` is the identity. -/
theorem FinPointed.proj_one_zero : proj 1 0 = 𝟙 (of 1) :=
  hom_ext' fun i => by
    rcases i with _ | i
    · rfl
    · rw [Fin.fin_one_eq_zero i]
      rfl

/-- Value: `δ_0 : ⟨2⟩ → ⟨1⟩` keeps the first point and sends the second to the basepoint. -/
theorem FinPointed.proj_two_zero_apply :
    (proj 2 0).hom.toFun (some 0) = some 0 ∧ (proj 2 0).hom.toFun (some 1) = none :=
  ⟨rfl, rfl⟩

/-- Value: the multiplication `X⟨ℓ⟩ → X⟨1⟩` of the Γ-set of a commutative monoid `M` is the sum
`Mˡ → M` of the monoid. -/
theorem GammaObject.multiplication_monoidGammaSet (M : Type) [AddCommMonoid M] (l : ℕ)
    (x : Fin l → M) : (monoidGammaSet M).multiplication l x = fun _ => ∑ i, x i := by
  funext j
  have hj : (0 : Fin 1) = j := (Fin.fin_one_eq_zero j).symm
  change monoidPush M (fold l) x j = _
  simp [monoidPush, fold, ofPartial, hj]

/-- Value: for the integers the multiplication `ℤ² → ℤ` sends `(2, -5)` to `-3`. -/
theorem GammaObject.multiplication_monoidGammaSet_int :
    (monoidGammaSet ℤ).multiplication 2 ![2, -5] = ![-3] := by
  rw [GammaObject.multiplication_monoidGammaSet]
  funext j
  fin_cases j
  simp [Fin.sum_univ_two]

/-- Value: the map `X(δ_i) : X⟨ℓ⟩ → X⟨1⟩` of the Γ-set of a commutative monoid `M` is the `i`-th
coordinate `Mˡ → M`, so that `X⟨ℓ⟩` is the `ℓ`-fold power of `X⟨1⟩`. -/
theorem GammaObject.map_proj_monoidGammaSet (M : Type) [AddCommMonoid M] (l : ℕ) (i : Fin l)
    (x : Fin l → M) : (monoidGammaSet M).map (proj l i) x = fun _ => x i := by
  funext j
  have hj : (0 : Fin 1) = j := (Fin.fin_one_eq_zero j).symm
  change monoidPush M (proj l i) x j = _
  simp [monoidPush, proj, ofPartial, hj]

/-- Value: a Γ-object in a discrete category is constant, because any two finite pointed sets are
joined by a map; so the discrete category on `Bool` has exactly two Γ-objects. A family of
objects with no maps between its members would give infinitely many. -/
theorem GammaObject.card_discrete_bool : Nat.card (GammaObject (Discrete Bool)) = 2 := by
  have e : GammaObject (Discrete Bool) ≃ Bool :=
    { toFun := fun X => (X.obj (of 0)).as
      invFun := fun b => (Functor.const FinPointed).obj (Discrete.mk b)
      left_inv := fun X => Functor.ext
        (fun n => Discrete.ext (Discrete.eq_of_hom (X.map (zeroTo n))))
        (fun _ _ _ => Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

end CategoryTheory

namespace GammaSegalSanity

/-- The free Γ-set on one point, `Y_⟨1⟩ : ⟨n⟩ ↦ Hom(⟨1⟩, ⟨n⟩)`. -/
abbrev freeGammaSet : GammaObject Type := coyoneda.obj (op (of 1))

/-- The constant Γ-set at the truth values. -/
abbrev boolGammaSet : GammaObject Type := (Functor.const FinPointed).obj Bool

end GammaSegalSanity

namespace CategoryTheory

/-- In arity one the right leg of the multiplicative zigzag is the identity of `X⟨1⟩`: a
one-fold product is its factor. -/
theorem GammaObject.multiplicativeZigzag_one_map_snd {C : Type*} [Category C]
    [HasFiniteProducts C] (X : GammaObject C) :
    (X.multiplicativeZigzag 1).map WalkingSpan.Hom.snd = 𝟙 (X.obj (of 1)) :=
  X.multiplication_one

/-- The left leg `δ_⟨ℓ⟩` of the multiplicative zigzag of a special Γ-space is a weak equivalence:
up to homotopy the zigzag can be read as a map `X⟨1⟩^{×ℓ} → X⟨1⟩`, the `ℓ`-fold multiplication. -/
theorem GammaObject.weakEquivalences_multiplicativeZigzag_map_fst {X : GammaObject SSet.{u}}
    (hX : X.IsSpecial) (l : ℕ) :
    SSet.weakEquivalences ((X.multiplicativeZigzag l).map WalkingSpan.Hom.fst) :=
  SpecialGammaSegalMap.weakEquivalences_multiplicativeZigzag_fst hX l

/-- Value: the multiplicative zigzag of the Γ-set of a commutative monoid `M` in arity `ℓ` is
the span `Mˡ ← Mˡ → M` of the identity and the sum. At a family `x`, the `i`-th component of the
left leg is `x i`, and the right leg is the sum of the `x i`. -/
theorem GammaObject.multiplicativeZigzag_monoidGammaSet (M : Type) [AddCommMonoid M] (l : ℕ)
    (x : Fin l → M) :
    (∀ i : Fin l, Pi.π (fun _ : Fin l => (monoidGammaSet M).obj (of 1)) i
        (((monoidGammaSet M).multiplicativeZigzag l).map WalkingSpan.Hom.fst x) = fun _ => x i) ∧
      ((monoidGammaSet M).multiplicativeZigzag l).map WalkingSpan.Hom.snd x =
        fun _ => ∑ i, x i := by
  refine ⟨fun i => ?_, GammaObject.multiplication_monoidGammaSet M l x⟩
  exact (Types.pi_lift_π_apply (fun _ : Fin l => (monoidGammaSet M).obj (of 1))
    (fun i => (monoidGammaSet M).map (proj l i)) i x).trans
    (GammaObject.map_proj_monoidGammaSet M l i x)

/-- The left leg of the multiplicative zigzag of the Γ-set of a commutative monoid `M` is
invertible, as the source assumes: read backwards, the zigzag is the `ℓ`-fold addition
`Mˡ → M`. -/
theorem GammaObject.isIso_multiplicativeZigzag_map_fst_monoidGammaSet (M : Type)
    [AddCommMonoid M] (l : ℕ) :
    IsIso (((monoidGammaSet M).multiplicativeZigzag l).map WalkingSpan.Hom.fst) := by
  refine (isIso_iff_bijective _).2 ⟨fun x x' h => ?_, fun u => ?_⟩
  · funext i
    have e := congrArg (Pi.π (fun _ : Fin l => (monoidGammaSet M).obj (of 1)) i) h
    rw [(GammaObject.multiplicativeZigzag_monoidGammaSet M l x).1 i,
      (GammaObject.multiplicativeZigzag_monoidGammaSet M l x').1 i] at e
    exact congrFun e 0
  · refine ⟨fun i => Pi.π (fun _ : Fin l => (monoidGammaSet M).obj (of 1)) i u 0,
      Types.limit_ext _ _ _ fun ⟨i⟩ => ?_⟩
    refine ((GammaObject.multiplicativeZigzag_monoidGammaSet M l _).1 i).trans ?_
    funext j
    rw [Fin.fin_one_eq_zero j]

/-- The components of the left leg of the multiplicative zigzag of the free Γ-set on one point,
`Y_⟨1⟩ : ⟨n⟩ ↦ Hom(⟨1⟩, ⟨n⟩)`: the `i`-th one composes with `δ_i`. -/
theorem GammaObject.multiplicativeZigzag_map_fst_free_π (l : ℕ) (i : Fin l) (f : of 1 ⟶ of l) :
    Pi.π (fun _ : Fin l => freeGammaSet.obj (of 1)) i
        ((freeGammaSet.multiplicativeZigzag l).map WalkingSpan.Hom.fst f) = f ≫ proj l i :=
  Types.pi_lift_π_apply (fun _ : Fin l => freeGammaSet.obj (of 1))
    (fun i => freeGammaSet.map (proj l i)) i f

/-- The left leg of the multiplicative zigzag of the free Γ-set on one point is injective in
every arity: a point of `⟨ℓ⟩` is known from its images under the maps `δ_i`. -/
theorem GammaObject.injective_multiplicativeZigzag_map_fst_free (l : ℕ) :
    Function.Injective ((freeGammaSet.multiplicativeZigzag l).map WalkingSpan.Hom.fst) := by
  intro (f : of 1 ⟶ of l) (g : of 1 ⟶ of l) h
  have key : ∀ i : Fin l, f ≫ proj l i = g ≫ proj l i := fun i => by
    rw [← GammaObject.multiplicativeZigzag_map_fst_free_π,
      ← GammaObject.multiplicativeZigzag_map_fst_free_π, h]
  -- the image under `δ_j` tells whether a point is `j`
  have val : ∀ (e : of 1 ⟶ of l) (j : Fin l), e.hom.toFun (some 0) = some j ↔
      (e ≫ proj l j).hom.toFun (some 0) = some 0 := by
    intro e j
    change _ ↔ (proj l j).hom.toFun (e.hom.toFun (some 0)) = some 0
    rcases e.hom.toFun (some 0) with _ | j'
    · exact ⟨fun h => absurd h (by simp),
        fun h => absurd ((proj l j).hom.map_point.symm.trans h) (by simp)⟩
    · change some j' = some j ↔ (if j' = j then some 0 else none) = some 0
      by_cases hj : j' = j <;> simp [hj]
  refine hom_ext' fun x => ?_
  rcases x with _ | x
  · exact f.hom.map_point.trans g.hom.map_point.symm
  · rw [Fin.fin_one_eq_zero x]
    rcases hf : f.hom.toFun (some 0) with _ | j
    · rcases hg : g.hom.toFun (some 0) with _ | j
      · rfl
      · exact absurd ((val f j).2 ((key j) ▸ (val g j).1 hg)) (by simp [hf])
    · exact ((val g j).2 ((key j) ▸ (val f j).1 hf)).symm

/-- Non-example: for the free Γ-set on one point the left leg of the multiplicative zigzag is
not invertible in arity two: the pair `(1, 1)` of points of `⟨1⟩` is not the pair of the images
of any point of `⟨2⟩`. This Γ-set is not special, and its zigzag encodes no multiplication. -/
theorem GammaObject.not_isIso_multiplicativeZigzag_map_fst_free :
    ¬ IsIso ((freeGammaSet.multiplicativeZigzag 2).map WalkingSpan.Hom.fst) := by
  intro h
  let u : ∏ᶜ fun _ : Fin 2 => freeGammaSet.obj (of 1) :=
    (Pi.lift fun _ => ↾fun _ : PUnit => 𝟙 (of 1)) PUnit.unit
  obtain ⟨(f : of 1 ⟶ of 2), hf⟩ := ((isIso_iff_bijective _).1 h).2 u
  have e : ∀ i : Fin 2, f ≫ proj 2 i = 𝟙 (of 1) := fun i =>
    (GammaObject.multiplicativeZigzag_map_fst_free_π 2 i f).symm.trans
      ((congrArg (Pi.π (fun _ : Fin 2 => freeGammaSet.obj (of 1)) i) hf).trans
        (Types.pi_lift_π_apply _ _ i PUnit.unit))
  have e₀ : (proj 2 0).hom.toFun (f.hom.toFun (some 0)) = some 0 :=
    congrArg (fun φ : of 1 ⟶ of 1 => φ.hom.toFun (some 0)) (e 0)
  have e₁ : (proj 2 1).hom.toFun (f.hom.toFun (some 0)) = some 0 :=
    congrArg (fun φ : of 1 ⟶ of 1 => φ.hom.toFun (some 0)) (e 1)
  generalize f.hom.toFun (some 0) = o at e₀ e₁
  rcases o with _ | j
  · exact absurd e₀ (by decide)
  · fin_cases j
    · exact absurd e₁ (by decide)
    · exact absurd e₀ (by decide)

/-- Non-example: the constant Γ-set at the truth values. The right leg of its multiplicative
zigzag in arity two is invertible, and the left leg, the diagonal of the truth values, is not:
the two legs are not interchangeable. -/
theorem GammaObject.multiplicativeZigzag_const_bool :
    IsIso ((boolGammaSet.multiplicativeZigzag 2).map WalkingSpan.Hom.snd) ∧
      ¬ IsIso ((boolGammaSet.multiplicativeZigzag 2).map WalkingSpan.Hom.fst) := by
  refine ⟨inferInstanceAs (IsIso (𝟙 Bool)), fun h => ?_⟩
  let u : ∏ᶜ fun _ : Fin 2 => Bool :=
    (Pi.lift fun i : Fin 2 => ↾fun _ : PUnit => ![true, false] i) PUnit.unit
  obtain ⟨(b : Bool), hb⟩ := ((isIso_iff_bijective _).1 h).2 u
  have e : ∀ i : Fin 2, b = ![true, false] i := fun i =>
    ((Types.pi_lift_π_apply (fun _ : Fin 2 => Bool) (fun _ => 𝟙 Bool) i b).symm.trans
      (congrArg (Pi.π (fun _ : Fin 2 => Bool) i) hb)).trans
      (Types.pi_lift_π_apply _ _ i PUnit.unit)
  exact absurd ((e 0).symm.trans (e 1)) (by decide)

end CategoryTheory

namespace GammaSegalSanity

/-- The pushforward along the collapse onto the first block keeps the first entries. -/
theorem monoidPush_collapseLeft (M : Type) [AddCommMonoid M] (k l : ℕ) (x : Fin (k + l) → M) :
    monoidPush M (collapseLeft k l) x = fun j => x (Fin.castAdd l j) := by
  funext j
  simp [monoidPush, collapseLeft, ofPartial, Fin.sum_univ_add]

/-- The pushforward along the collapse onto the last block keeps the last entries. -/
theorem monoidPush_collapseRight (M : Type) [AddCommMonoid M] (k l : ℕ) (x : Fin (k + l) → M) :
    monoidPush M (collapseRight k l) x = fun j => x (Fin.natAdd k j) := by
  funext j
  simp [monoidPush, collapseRight, ofPartial, Fin.sum_univ_add]

/-- A family in `M^{k+l}` is a pair of families in `M^k` and `M^l`. -/
theorem bijective_monoidPush_collapse (M : Type) [AddCommMonoid M] (k l : ℕ) :
    Function.Bijective fun x : Fin (k + l) → M =>
      (monoidPush M (collapseLeft k l) x, monoidPush M (collapseRight k l) x) := by
  simp only [monoidPush_collapseLeft, monoidPush_collapseRight]
  refine ⟨fun x y h => ?_, fun p => ⟨Fin.append p.1 p.2, ?_⟩⟩
  · simp only [Prod.mk.injEq] at h
    funext i
    exact Fin.addCases (fun j => congrFun h.1 j) (fun j => congrFun h.2 j) i
  · exact Prod.ext (funext fun j => Fin.append_left _ _ j) (funext fun j => Fin.append_right _ _ j)

end GammaSegalSanity

namespace GammaSegalSanity

open DiscretePresheaf

/-- Maps into a levelwise discrete Γ-set `G` with bijective Segal maps and one point at `⟨0⟩`
extend uniquely along each of Segal's Γ-maps `t_{k,l}` and `τ`. -/
theorem bijective_comp_of_localizingMaps_gammaSet (G : GammaObject Type)
    (h₁ : ∀ k l : ℕ, Function.Bijective fun g : G.obj (of (k + l)) =>
      (G.map (collapseLeft k l) g, G.map (collapseRight k l) g))
    (h₀ : Nonempty (Unique (G.obj (of 0)))) ⦃A B : GammaObject SSet.{0}⦄ (s : A ⟶ B)
    (hs : GammaObject.localizingMaps s) :
    Function.Bijective fun ψ : B ⟶ G ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ := by
  rcases hs with ⟨⟨k, l⟩⟩ | ⟨⟨⟩⟩
  · refine bijective_comp_of_pushout_repr (ofPartial (m := k) (n := 0) fun _ => none)
      (ofPartial (m := l) (n := 0) fun _ => none) (collapseLeft k l) (collapseRight k l)
      (GammaObject.segalLocalizer k l) (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _) G
      (fun g g' e1 e2 => (h₁ k l).1 (Prod.ext e1 e2)) fun p q _ => ?_
    obtain ⟨g, hg⟩ := (h₁ k l).2 (p, q)
    exact ⟨g, (Prod.mk.inj hg).1, (Prod.mk.inj hg).2⟩
  · exact bijective_initial_to_comp_repr (of 0) G h₀

/-- Maps into a constant levelwise discrete Δ-set extend uniquely along each of Rezk's maps
`φ_{a,b}` and `N(J) → Y_[0]`: the simplicial sets that these maps are glued from are
connected. -/
theorem bijective_comp_of_rezkLocalizingMaps_const (T : Type)
    ⦃A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B)
    (hs : SimplicialPresheaf.rezkLocalizingMaps s) :
    Function.Bijective fun ψ : B ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T ⋙
      Functor.const SimplexCategoryᵒᵖ => s ≫ ψ := by
  have key : ∀ {X X' : SSet.{0}} (i : X ⟶ X') (_ : X _⦋0⦌), HasConstantMaps X →
      HasConstantMaps X' → Function.Bijective
        fun ψ : SimplicialPresheaf.discrete.obj X' ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T ⋙
          Functor.const SimplexCategoryᵒᵖ => SimplicialPresheaf.discrete.map i ≫ ψ :=
    fun i x hX hX' => (bijective_whiskerRight_comp_iff i _).2
      (bijective_comp_of_hasConstantMaps i x hX hX' T)
  rcases hs with ⟨⟨a, b⟩⟩ | ⟨⟨⟩⟩
  · refine bijective_comp_of_pushout_of_bijective _ _ (SimplicialPresheaf.deltaSegalLocalizer a b)
      ?_ ?_
    · rw [SimplicialPresheaf.deltaSegalLocalizer, pushout.inl_desc]
      exact key _ (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0)))
        (hasConstantMaps_stdSimplex a)
        (hasConstantMaps_stdSimplex (a + b))
    · exact (key _ (SSet.yonedaEquiv (𝟙 Δ[0])) (hasConstantMaps_stdSimplex 0)
        (hasConstantMaps_stdSimplex b)).1
  · exact key _ SSet.coherentIso.x₀ hasConstantMaps_coherentIso (hasConstantMaps_stdSimplex 0)

end GammaSegalSanity


namespace CategoryTheory

open DiscretePresheaf

/-- A levelwise discrete Γ-space `G` is local for the maps `t_{κ,ℓ}` and `τ` exactly when its
Segal maps `G⟨κ+ℓ⟩ → G⟨κ⟩ × G⟨ℓ⟩` are bijections and `G⟨0⟩` is a point, that is, when `G` is the
Γ-set of a commutative monoid structure on `G⟨1⟩`. -/
theorem GammaObject.isLocal_discrete_iff (G : GammaObject Type) :
    SimplicialPresheaf.IsLocal GammaObject.localizingMaps
        (G ⋙ Functor.const SimplexCategoryᵒᵖ) ↔
      (∀ k l : ℕ, Function.Bijective fun g : G.obj (of (k + l)) =>
        (G.map (collapseLeft k l) g, G.map (collapseRight k l) g)) ∧
      Nonempty (Unique (G.obj (of 0))) := by
  constructor
  · intro hG
    have hbij : ∀ ⦃A B : GammaObject SSet.{0}⦄ (s : A ⟶ B), GammaObject.localizingMaps s →
        Function.Bijective fun ψ : B ⟶ G ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ ψ :=
      fun A B s hs => (weakEquivalences_mappingSpacePrecomp_iff s G).1 (hG.2 s hs)
    have h0 : Nonempty (Unique (G.obj (of 0))) := by
      have hτ := hbij _ GammaObject.localizingMaps_basepoint
      obtain ⟨φ, -⟩ := hτ.2 (initial.to _)
      refine ⟨⟨⟨reprHomEquiv (of 0) G φ⟩, fun z => ?_⟩⟩
      by_contra hz
      exact not_injective_initial_to_comp_repr (of 0) G hz hτ.1
    refine ⟨fun k l => ?_, h0⟩
    obtain ⟨h0⟩ := h0
    have ht := hbij _ (GammaObject.localizingMaps_segal k l)
    have inl_s : pushout.inl _ _ ≫ GammaObject.segalLocalizer k l =
        GammaObject.representable.map (collapseLeft k l).op := pushout.inl_desc _ _ _
    have inr_s : pushout.inr _ _ ≫ GammaObject.segalLocalizer k l =
        GammaObject.representable.map (collapseRight k l).op := pushout.inr_desc _ _ _
    have hL : ∀ φ : GammaObject.representable.obj (op (of (k + l))) ⟶
        G ⋙ Functor.const SimplexCategoryᵒᵖ,
        reprHomEquiv (of k) G (pushout.inl _ _ ≫ GammaObject.segalLocalizer k l ≫ φ) =
          G.map (collapseLeft k l) (reprHomEquiv (of (k + l)) G φ) := fun φ =>
      (congrArg (reprHomEquiv (of k) G)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) inl_s))).trans
        (reprHomEquiv_comp (collapseLeft k l) G φ)
    have hR : ∀ φ : GammaObject.representable.obj (op (of (k + l))) ⟶
        G ⋙ Functor.const SimplexCategoryᵒᵖ,
        reprHomEquiv (of l) G (pushout.inr _ _ ≫ GammaObject.segalLocalizer k l ≫ φ) =
          G.map (collapseRight k l) (reprHomEquiv (of (k + l)) G φ) := fun φ =>
      (congrArg (reprHomEquiv (of l) G)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) inr_s))).trans
        (reprHomEquiv_comp (collapseRight k l) G φ)
    constructor
    · intro g g' e
      have e₁ := congrArg _root_.Prod.fst e
      have e₂ := congrArg _root_.Prod.snd e
      refine (reprHomEquiv (of (k + l)) G).symm.injective (ht.1 (pushout.hom_ext ?_ ?_))
      · refine (reprHomEquiv (of k) G).injective ((hL _).trans (Eq.trans ?_ (hL _).symm))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact e₁
      · refine (reprHomEquiv (of l) G).injective ((hR _).trans (Eq.trans ?_ (hR _).symm))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact e₂
    · rintro ⟨p, q⟩
      obtain ⟨φ, hφ⟩ := ht.2 (pushout.desc ((reprHomEquiv (of k) G).symm p)
        ((reprHomEquiv (of l) G).symm q)
        ((reprHomEquiv (of 0) G).injective ((h0.uniq _).trans (h0.uniq _).symm)))
      refine ⟨reprHomEquiv (of (k + l)) G φ, Prod.ext ?_ ?_⟩
      · exact (hL φ).symm.trans ((congrArg (fun χ => reprHomEquiv (of k) G (pushout.inl _ _ ≫ χ))
          hφ).trans ((congrArg (reprHomEquiv (of k) G) (pushout.inl_desc _ _ _)).trans
            (Equiv.apply_symm_apply _ p)))
      · exact (hR φ).symm.trans ((congrArg (fun χ => reprHomEquiv (of l) G (pushout.inr _ _ ≫ χ))
          hφ).trans ((congrArg (reprHomEquiv (of l) G) (pushout.inr_desc _ _ _)).trans
            (Equiv.apply_symm_apply _ q)))
  · rintro ⟨h₁, h₀⟩
    exact ⟨injectiveFibrations_disc G, fun A B s hs =>
      (weakEquivalences_mappingSpacePrecomp_iff s G).2
        (bijective_comp_of_localizingMaps_gammaSet G h₁ h₀ s hs)⟩

/-- The Γ-set of a commutative monoid `M`, made levelwise discrete, is a local Γ-space: a family
in `M^{κ+ℓ}` is a pair of families in `M^κ` and `M^ℓ`, and `M⁰` is a point. For `M = ℤ` it is not
contractible at any `⟨n⟩` with `n ≥ 1`. -/
theorem GammaObject.isLocal_monoidGammaSet (M : Type) [AddCommMonoid M] :
    SimplicialPresheaf.IsLocal GammaObject.localizingMaps
      (monoidGammaSet M ⋙ Functor.const SimplexCategoryᵒᵖ) :=
  (GammaObject.isLocal_discrete_iff _).2
    ⟨bijective_monoidPush_collapse M, ⟨(Pi.uniqueOfIsEmpty _ : Unique (Fin 0 → M))⟩⟩

/-- The representable Γ-space `Y_⟨1⟩`, the free Γ-set on one point, is not local: its value at
`⟨2⟩` has three points, the square of its value at `⟨1⟩` has four. -/
theorem GammaObject.not_isLocal_representable_one :
    ¬ SimplicialPresheaf.IsLocal GammaObject.localizingMaps
      (GammaObject.representable.obj (op (of 1))) := by
  intro h
  have hb := ((GammaObject.isLocal_discrete_iff (coyoneda.obj (op (of 1)))).1 h).1 1 1
  have hc := Nat.card_eq_of_bijective _ hb
  rw [Nat.card_prod] at hc
  have h2 : Nat.card (of 1 ⟶ of (1 + 1)) = 3 := FinPointed.card_hom_one_of 2
  have h1 : Nat.card (of 1 ⟶ of 1) = 2 := FinPointed.card_hom_one_of 1
  have h2' : Nat.card ((coyoneda.obj (op (of 1))).obj (of (1 + 1))) = 3 := h2
  have h1' : Nat.card ((coyoneda.obj (op (of 1))).obj (of 1)) = 2 := h1
  rw [h2', h1'] at hc
  exact absurd hc (by decide)

end CategoryTheory

namespace CategoryTheory

/-- Fibrancy is part of locality: a constant simplicial presheaf that is local, for whatever class
of maps, is constant at a Kan complex (lift horns along the horn inclusions of constant
presheaves, which are levelwise monomorphisms and weak equivalences). -/
theorem SimplicialPresheaf.kanComplex_of_isLocal_const {J : Type u} [SmallCategory J] (j : J)
    (S : MorphismProperty (J ⥤ SSet.{u})) (W : SSet.{u})
    (h : SimplicialPresheaf.IsLocal S ((Functor.const J).obj W)) : SSet.KanComplex W :=
  SSet.KanHomotopy.kanComplex_of_injectiveFibrations_const j W h.1

/-- The constant Γ-space at the horn `Λ[2, 1]` is local for no class of maps, not even for the
empty class, for which the condition on mapping spaces is void: the horn is not a Kan complex,
so this Γ-space is not injectively fibrant. -/
theorem GammaObject.not_isLocal_const_horn (S : MorphismProperty (GammaObject SSet.{0})) :
    ¬ SimplicialPresheaf.IsLocal S ((Functor.const FinPointed).obj (Λ[2, 1] : SSet.{0})) :=
  fun h => SSet.KanHomotopy.not_kanComplex_horn₂₁
    (SimplicialPresheaf.kanComplex_of_isLocal_const (of 0) S _ h)

end CategoryTheory

namespace GammaSegalSanity

/-- `⟨0⟩` is a terminal object of `Γ^op`. -/
def isTerminalOfZero : IsTerminal (of 0) :=
  IsTerminal.ofUniqueHom (fun n => ofPartial (m := n) (n := 0) fun _ => none)
    fun _ _ => hom_ext' fun _ => Subsingleton.elim _ _

end GammaSegalSanity

namespace CategoryTheory

open SSet.MappingSpace

/-- A constant Γ-space sees every `t_{κ,ℓ}` as an isomorphism of mapping spaces: by the Yoneda
lemma the maps from `Y_⟨n⟩` to a cotensor of it do not depend on `n`. -/
theorem GammaObject.isIso_mappingSpacePrecomp_segalLocalizer_const (W : SSet.{0}) (k l : ℕ) :
    IsIso (SimplicialPresheaf.mappingSpacePrecomp (GammaObject.segalLocalizer k l)
      ((Functor.const FinPointed).obj W)) := by
  refine isIso_mappingSpacePrecomp_of_bijective _ _ fun K => ?_
  have hid : ∀ {a b : FinPointed} (f : a ⟶ b), Function.Bijective
      fun v : K ⟶ ((Functor.const FinPointed).obj W).obj a =>
        v ≫ ((Functor.const FinPointed).obj W).map f := fun f =>
    ⟨fun v v' e => (Category.comp_id v).symm.trans (e.trans (Category.comp_id v')),
      fun v => ⟨v, Category.comp_id v⟩⟩
  refine DiscretePresheaf.bijective_comp_of_pushout_of_bijective _ _
    (GammaObject.segalLocalizer k l) ?_ ?_
  · have inl_s : pushout.inl _ _ ≫ GammaObject.segalLocalizer k l =
        discreteCoyonedaMap (collapseLeft k l) := pushout.inl_desc _ _ _
    rw [inl_s]
    exact bijective_discreteCoyonedaMap_comp (collapseLeft k l) K _ (hid _)
  · exact injective_discreteCoyonedaMap_comp (ofPartial (m := l) (n := 0) fun _ => none) K _
      (hid _).1

/-- The value at `⟨0⟩` of a local Γ-space is weakly contractible: by the Yoneda lemma
`Map(Y_⟨0⟩, Z)` is `Z⟨0⟩`, and `Map(∅, Z)` is a point. -/
theorem GammaObject.weakEquivalences_obj_zero_of_isLocal (Z : GammaObject SSet.{0})
    (hZ : SimplicialPresheaf.IsLocal GammaObject.localizingMaps Z) :
    SSet.weakEquivalences (SSet.stdSimplex.isTerminalObj₀.from (Z.obj (of 0))) :=
  (weakEquivalences_mappingSpacePrecomp_initial_iff (of 0) Z).1
    (hZ.2 _ GammaObject.localizingMaps_basepoint)

/-- A local Γ-space that is not levelwise discrete: the constant Γ-space at the codiscrete
simplicial set on a nonempty type `T` (every tuple of elements of `T` is a simplex). It lifts
against every levelwise monomorphism, it sees every `t_{κ,ℓ}` as an isomorphism, and `Map(τ, −)`
is the map from the codiscrete simplicial set to the point, a weak equivalence. -/
theorem GammaObject.isLocal_const_codisc (T : Type) [Nonempty T] :
    SimplicialPresheaf.IsLocal GammaObject.localizingMaps
      ((Functor.const FinPointed).obj (SSet.codisc T)) := by
  refine ⟨injectiveFibrations_const_codisc isTerminalOfZero T, fun A B s hs => ?_⟩
  rcases (MorphismProperty.sup_iff _ _ _).1 hs with ⟨⟨k, l⟩⟩ | ⟨⟨⟩⟩
  · have := GammaObject.isIso_mappingSpacePrecomp_segalLocalizer_const (SSet.codisc T) k l
    exact SSet.KanHomotopy.weakEquivalences_isIso _
  · exact (weakEquivalences_mappingSpacePrecomp_initial_iff (of 0) _).2
      (weakEquivalences_from_codisc T)

end CategoryTheory

namespace GammaSegalSanity

open DiscretePresheaf

/-- Two simplices of a product of simplicial sets with the same components are equal. -/
theorem prod_ext_simplex {A B : SSet.{u}} {n : SimplexCategoryᵒᵖ} {p q : (A ⨯ B).obj n}
    (h₁ : (prod.fst : A ⨯ B ⟶ A).app n p = (prod.fst : A ⨯ B ⟶ A).app n q)
    (h₂ : (prod.snd : A ⨯ B ⟶ B).app n p = (prod.snd : A ⨯ B ⟶ B).app n q) : p = q := by
  induction n using Opposite.rec with | _ n => ?_
  apply SSet.yonedaEquiv.symm.injective
  refine prod.hom_ext ?_ ?_
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₂]

/-- The vertices of a product of simplicial sets are the pairs of vertices. -/
theorem bijective_prod_vertices (A B : SSet.{u}) :
    Function.Bijective fun p : (A ⨯ B) _⦋0⦌ =>
      ((prod.fst : A ⨯ B ⟶ A).app _ p, (prod.snd : A ⨯ B ⟶ B).app _ p) := by
  refine ⟨fun p q h => prod_ext_simplex (Prod.mk.inj h).1 (Prod.mk.inj h).2, fun ⟨a, b⟩ => ?_⟩
  refine ⟨SSet.yonedaEquiv (prod.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b)), ?_⟩
  refine Prod.ext ?_ ?_
  · change (prod.fst : A ⨯ B ⟶ A).app _ (SSet.yonedaEquiv _) = a
    rw [← SSet.yonedaEquiv_comp, prod.lift_fst, Equiv.apply_symm_apply]
  · change (prod.snd : A ⨯ B ⟶ B).app _ (SSet.yonedaEquiv _) = b
    rw [← SSet.yonedaEquiv_comp, prod.lift_snd, Equiv.apply_symm_apply]

/-- A discrete simplicial set is levelwise constant. -/
theorem isLevelwiseConstant_disc (T : Type u) : IsLevelwiseConstant (disc T) :=
  fun _ _ _ _ _ => rfl

/-- A product of levelwise constant simplicial sets is levelwise constant. -/
theorem isLevelwiseConstant_prod {A B : SSet.{u}} (hA : IsLevelwiseConstant A)
    (hB : IsLevelwiseConstant B) : IsLevelwiseConstant (A ⨯ B) := by
  intro n k x φ ψ
  refine prod_ext_simplex ?_ ?_
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact hA _ φ ψ
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact hB _ φ ψ

/-- The point `Δ[0]` is levelwise constant. -/
theorem isLevelwiseConstant_stdSimplex_zero : IsLevelwiseConstant (Δ[0] : SSet.{u}) :=
  fun _ _ _ _ _ => stdSimplex_zero_ext _ _

end GammaSegalSanity

namespace CategoryTheory

open DiscretePresheaf GammaSegalSanity

/-- A levelwise discrete Γ-space `G` is special exactly when the maps `G⟨κ+ℓ⟩ → G⟨κ⟩ × G⟨ℓ⟩`
are bijections and `G⟨0⟩` is a point: for discrete simplicial sets the weak equivalences are
the bijections. -/
theorem GammaObject.isSpecial_discrete_iff (G : GammaObject Type) :
    GammaObject.IsSpecial (G ⋙ Functor.const SimplexCategoryᵒᵖ) ↔
      (∀ k l : ℕ, Function.Bijective fun g : G.obj (of (k + l)) =>
        (G.map (collapseLeft k l) g, G.map (collapseRight k l) g)) ∧
      Nonempty (Unique (G.obj (of 0))) := by
  let X : GammaObject SSet.{0} := G ⋙ Functor.const SimplexCategoryᵒᵖ
  have hprod : ∀ k l : ℕ, IsLevelwiseConstant (X.obj (of k) ⨯ X.obj (of l)) := fun k l =>
    isLevelwiseConstant_prod (isLevelwiseConstant_disc _) (isLevelwiseConstant_disc _)
  have hvert : ∀ k l : ℕ, Function.Bijective
      ((prod.lift (X.map (collapseLeft k l)) (X.map (collapseRight k l))).app (op ⦋0⦌)) ↔
      Function.Bijective fun g : G.obj (of (k + l)) =>
        (G.map (collapseLeft k l) g, G.map (collapseRight k l) g) := by
    intro k l
    have hc : (fun g : G.obj (of (k + l)) =>
        (G.map (collapseLeft k l) g, G.map (collapseRight k l) g)) =
        (fun p : (X.obj (of k) ⨯ X.obj (of l)) _⦋0⦌ =>
          ((prod.fst : X.obj (of k) ⨯ X.obj (of l) ⟶ X.obj (of k)).app _ p,
            (prod.snd : X.obj (of k) ⨯ X.obj (of l) ⟶ X.obj (of l)).app _ p)) ∘
          ((prod.lift (X.map (collapseLeft k l)) (X.map (collapseRight k l))).app (op ⦋0⦌)) := by
      funext g
      refine Prod.ext ?_ ?_
      · change G.map (collapseLeft k l) g = ((prod.lift (X.map (collapseLeft k l))
          (X.map (collapseRight k l)) ≫ prod.fst).app (op ⦋0⦌)) g
        rw [prod.lift_fst]
        rfl
      · change G.map (collapseRight k l) g = ((prod.lift (X.map (collapseLeft k l))
          (X.map (collapseRight k l)) ≫ prod.snd).app (op ⦋0⦌)) g
        rw [prod.lift_snd]
        rfl
    rw [hc, Function.Bijective.of_comp_iff' (bijective_prod_vertices _ _)]
  have hzero : Function.Bijective
      ((SSet.stdSimplex.isTerminalObj₀.from (X.obj (of 0))).app (op ⦋0⦌)) ↔
      Nonempty (Unique (G.obj (of 0))) := by
    constructor
    · intro h
      obtain ⟨x, -⟩ := h.2 (SSet.stdSimplex.const 0 0 (op ⦋0⦌))
      exact ⟨⟨⟨x⟩, fun y => h.1 (stdSimplex_zero_ext _ _)⟩⟩
    · rintro ⟨hu⟩
      exact ⟨fun x y _ => (hu.uniq x).trans (hu.uniq y).symm,
        fun y => ⟨hu.default, stdSimplex_zero_ext _ _⟩⟩
  constructor
  · rintro ⟨h₁, h₀⟩
    exact ⟨fun k l => (hvert k l).1 ((isLevelwiseConstant_disc _).bijective_of_weakEquivalences
        (hprod k l) _ (h₁ k l)),
      hzero.1 ((isLevelwiseConstant_disc _).bijective_of_weakEquivalences
        isLevelwiseConstant_stdSimplex_zero _ h₀)⟩
  · rintro ⟨h₁, h₀⟩
    refine ⟨fun k l => ?_, ?_⟩
    · have := (isLevelwiseConstant_disc _).isIso (hprod k l) _ ((hvert k l).2 (h₁ k l))
      exact DiscretePresheaf.weakEquivalences_of_isIso _
    · have := (isLevelwiseConstant_disc _).isIso isLevelwiseConstant_stdSimplex_zero _
        (hzero.2 h₀)
      exact DiscretePresheaf.weakEquivalences_of_isIso _

/-- **Local objects are Segal's special Γ-objects**, on levelwise discrete Γ-spaces: such a
Γ-space is local for the maps `t_{κ,ℓ}` and `τ` exactly when it is special. -/
theorem GammaObject.isLocal_discrete_iff_isSpecial (G : GammaObject Type) :
    SimplicialPresheaf.IsLocal GammaObject.localizingMaps
        (G ⋙ Functor.const SimplexCategoryᵒᵖ) ↔
      GammaObject.IsSpecial (G ⋙ Functor.const SimplexCategoryᵒᵖ) :=
  (GammaObject.isLocal_discrete_iff G).trans (GammaObject.isSpecial_discrete_iff G).symm

/-- Segal's example: the Γ-set `⟨n⟩ ↦ Mⁿ` of a commutative monoid is special. -/
theorem GammaObject.isSpecial_monoidGammaSet (M : Type) [AddCommMonoid M] :
    GammaObject.IsSpecial (monoidGammaSet M ⋙ Functor.const SimplexCategoryᵒᵖ) :=
  (GammaObject.isLocal_discrete_iff_isSpecial _).1 (GammaObject.isLocal_monoidGammaSet M)

/-- The representable Γ-space `Y_⟨1⟩`, the free Γ-set on one point, is not special. -/
theorem GammaObject.not_isSpecial_representable_one :
    ¬ GammaObject.IsSpecial (GammaObject.representable.obj (op (of 1))) := fun h =>
  GammaObject.not_isLocal_representable_one
    ((GammaObject.isLocal_discrete_iff_isSpecial (coyoneda.obj (op (of 1)))).2 h)

/-- Localising at more maps leaves fewer local objects. -/
theorem SimplicialPresheaf.IsLocal.of_le {J : Type u} [SmallCategory J]
    {S S' : MorphismProperty (J ⥤ SSet.{u})} (h : S ≤ S') {Z : J ⥤ SSet.{u}}
    (hZ : SimplicialPresheaf.IsLocal S' Z) : SimplicialPresheaf.IsLocal S Z :=
  ⟨hZ.1, fun _ _ s hs => hZ.2 s (h _ hs)⟩

/-- The maps at which one localises are local weak equivalences. -/
theorem SimplicialPresheaf.le_localWeakEquivalences {J : Type u} [SmallCategory J]
    (S : MorphismProperty (J ⥤ SSet.{u})) : S ≤ SimplicialPresheaf.localWeakEquivalences S :=
  fun _ _ f hf _ hZ => hZ.2 f hf

/-- Localising at more maps gives more local weak equivalences. -/
theorem SimplicialPresheaf.localWeakEquivalences_mono {J : Type u} [SmallCategory J]
    {S S' : MorphismProperty (J ⥤ SSet.{u})} (h : S ≤ S') :
    SimplicialPresheaf.localWeakEquivalences S ≤ SimplicialPresheaf.localWeakEquivalences S' :=
  fun _ _ _ hf Z hZ => hf Z (hZ.of_le h)

/-- Localising at more maps gives fewer local fibrations. -/
theorem SimplicialPresheaf.localFibrations_anti {J : Type u} [SmallCategory J]
    {S S' : MorphismProperty (J ⥤ SSet.{u})} (h : S ≤ S') :
    SimplicialPresheaf.localFibrations S' ≤ SimplicialPresheaf.localFibrations S :=
  MorphismProperty.antitone_rlp
    (inf_le_inf_left _ (SimplicialPresheaf.localWeakEquivalences_mono h))

/-- A local fibration lifts against every monomorphism at which one localises. -/
theorem SimplicialPresheaf.hasLiftingProperty_of_localFibrations {J : Type u} [SmallCategory J]
    {S : MorphismProperty (J ⥤ SSet.{u})} {A B X Y : J ⥤ SSet.{u}} {s : A ⟶ B} (hs : S s)
    (hmono : SimplicialPresheaf.injectiveCofibrations J s) {p : X ⟶ Y}
    (hp : SimplicialPresheaf.localFibrations S p) : HasLiftingProperty s p :=
  hp s ⟨hmono, SimplicialPresheaf.le_localWeakEquivalences S _ hs⟩

/-- A levelwise discrete local object is fibrant in the localisation: a monomorphic local weak
equivalence `A → B` induces a bijection on maps into it, so every map from `A` extends to `B`. -/
theorem SimplicialPresheaf.localFibrations_of_isLocal_discrete {J : Type} [SmallCategory J]
    (S : MorphismProperty (J ⥤ SSet.{0})) (Z₀ : J ⥤ Type)
    (hZ : SimplicialPresheaf.IsLocal S (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ)) :
    SimplicialPresheaf.localFibrations S
      (terminal.from (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ)) := by
  intro A B i hi
  refine ⟨fun {t _} _ => ?_⟩
  obtain ⟨l, hl⟩ := ((weakEquivalences_mappingSpacePrecomp_iff i Z₀).1 (hi.2 _ hZ)).2 t
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := terminal.hom_ext _ _ }⟩⟩

/-- A set, as a constant levelwise discrete Δ-space, is local for Rezk's maps: their sources and
targets are connected. -/
theorem SimplicialPresheaf.isLocal_rezk_const (T : Type) :
    SimplicialPresheaf.IsLocal SimplicialPresheaf.rezkLocalizingMaps
      ((Functor.const SimplexCategoryᵒᵖ).obj T ⋙ Functor.const SimplexCategoryᵒᵖ) :=
  ⟨injectiveFibrations_disc _, fun _ _ s hs =>
    (weakEquivalences_mappingSpacePrecomp_iff s _).2
      (bijective_comp_of_rezkLocalizingMaps_const T s hs)⟩

/-- A set, as a constant levelwise discrete Δ-space, is fibrant in the Rezk model structure. -/
theorem SimplicialPresheaf.localFibrations_rezk_const (T : Type) :
    SimplicialPresheaf.localFibrations SimplicialPresheaf.rezkLocalizingMaps
      (terminal.from
        ((Functor.const SimplexCategoryᵒᵖ).obj T ⋙ Functor.const SimplexCategoryᵒᵖ)) :=
  SimplicialPresheaf.localFibrations_of_isLocal_discrete _ _
    (SimplicialPresheaf.isLocal_rezk_const T)

/-- The Γ-set of a commutative monoid is fibrant in the Γ-space model structure. -/
theorem GammaObject.localFibrations_monoidGammaSet (M : Type) [AddCommMonoid M] :
    SimplicialPresheaf.localFibrations GammaObject.localizingMaps
      (terminal.from (monoidGammaSet M ⋙ Functor.const SimplexCategoryᵒᵖ)) :=
  SimplicialPresheaf.localFibrations_of_isLocal_discrete _ _
    (GammaObject.isLocal_monoidGammaSet M)

end CategoryTheory

namespace GammaSegalSanity

open SSet.KanHomotopy

/-- Two-out-of-three for weak equivalences of simplicial sets: if `f` and `f ≫ g` are
weak equivalences, so is `g`. -/
theorem weakEquivalences_of_comp_of_left {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SSet.weakEquivalences f) (hfg : SSet.weakEquivalences (f ≫ g)) :
    SSet.weakEquivalences g := by
  intro W hW
  refine ⟨fun h => ?_, fun k k' ⟨H⟩ => ?_⟩
  · obtain ⟨k, Hk⟩ := (hfg W hW).1 (f ≫ h)
    rw [Category.assoc] at Hk
    exact ⟨k, (hf W hW).2 _ _ Hk⟩
  · have H' := homotopyPrecomp f H
    rw [← Category.assoc, ← Category.assoc] at H'
    exact (hfg W hW).2 _ _ ⟨H'⟩

/-- Two-out-of-three for weak equivalences of simplicial sets: if `g` and `f ≫ g` are
weak equivalences, so is `f`. -/
theorem weakEquivalences_of_comp_of_right {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : SSet.weakEquivalences g) (hfg : SSet.weakEquivalences (f ≫ g)) :
    SSet.weakEquivalences f := by
  intro W hW
  have : SSet.KanComplex W := hW
  refine ⟨fun v => ?_, fun h h' H => ?_⟩
  · obtain ⟨k, Hk⟩ := (hfg W hW).1 v
    exact ⟨g ≫ k, by rwa [Category.assoc] at Hk⟩
  · obtain ⟨k, Hk⟩ := (hg W hW).1 h
    obtain ⟨k', Hk'⟩ := (hg W hW).1 h'
    have A : Nonempty (SSet.Homotopy (f ≫ g ≫ k) (f ≫ h)) := ⟨homotopyPrecomp f Hk.some⟩
    have A' : Nonempty (SSet.Homotopy (f ≫ g ≫ k') (f ≫ h')) := ⟨homotopyPrecomp f Hk'.some⟩
    have B : Nonempty (SSet.Homotopy ((f ≫ g) ≫ k) ((f ≫ g) ≫ k')) := by
      rw [Category.assoc, Category.assoc]
      exact homotopy_trans (homotopy_trans A H) (homotopy_symm A')
    obtain ⟨K⟩ := (hfg W hW).2 _ _ B
    exact homotopy_trans (homotopy_trans (homotopy_symm Hk) ⟨homotopyPrecomp g K⟩) Hk'

/-- The target of a map at which the Γ-space model structure is localised is
representable, so it has a vertex over `⟨0⟩`. -/
theorem nonempty_target_of_localizingMaps ⦃A B : GammaObject SSet.{0}⦄ (s : A ⟶ B)
    (hs : GammaObject.localizingMaps s) : Nonempty ((B.obj (of 0)).obj (op ⦋0⦌)) := by
  rcases hs with ⟨⟨k, l⟩⟩ | ⟨⟨⟩⟩
  · exact ⟨(ofPartial fun _ => none : of (k + l) ⟶ of 0)⟩
  · exact ⟨𝟙 (of 0)⟩

end GammaSegalSanity

namespace CategoryTheory

open SSet.KanHomotopy GammaSegalSanity

/-- Every isomorphism is a local weak equivalence, whatever the maps one localises at. -/
theorem SimplicialPresheaf.localWeakEquivalences_of_isIso {J : Type u} [SmallCategory J]
    (S : MorphismProperty (J ⥤ SSet.{u})) {A B : J ⥤ SSet.{u}} (f : A ⟶ B) [IsIso f] :
    SimplicialPresheaf.localWeakEquivalences S f := fun Z _ => by
  have : IsIso (SimplicialPresheaf.mappingSpacePrecomp f Z) :=
    ⟨SimplicialPresheaf.mappingSpacePrecomp (inv f) Z, by
      rw [← mappingSpacePrecomp_comp, IsIso.inv_hom_id, mappingSpacePrecomp_id], by
      rw [← mappingSpacePrecomp_comp, IsIso.hom_inv_id, mappingSpacePrecomp_id]⟩
  exact weakEquivalences_isIso _

/-- Local weak equivalences are closed under composition. -/
theorem SimplicialPresheaf.localWeakEquivalences_comp {J : Type u} [SmallCategory J]
    {S : MorphismProperty (J ⥤ SSet.{u})} {A B C : J ⥤ SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : SimplicialPresheaf.localWeakEquivalences S f)
    (hg : SimplicialPresheaf.localWeakEquivalences S g) :
    SimplicialPresheaf.localWeakEquivalences S (f ≫ g) := fun Z hZ => by
  rw [mappingSpacePrecomp_comp]
  exact weakEquivalences_comp (hg Z hZ) (hf Z hZ)

/-- Two-out-of-three: if `f` and `f ≫ g` are local weak equivalences, so is `g`. -/
theorem SimplicialPresheaf.localWeakEquivalences_of_comp_of_left {J : Type u} [SmallCategory J]
    {S : MorphismProperty (J ⥤ SSet.{u})} {A B C : J ⥤ SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : SimplicialPresheaf.localWeakEquivalences S f)
    (hfg : SimplicialPresheaf.localWeakEquivalences S (f ≫ g)) :
    SimplicialPresheaf.localWeakEquivalences S g := fun Z hZ =>
  weakEquivalences_of_comp_of_right (hf Z hZ)
    (by rw [← mappingSpacePrecomp_comp]; exact hfg Z hZ)

/-- Two-out-of-three: if `g` and `f ≫ g` are local weak equivalences, so is `f`. -/
theorem SimplicialPresheaf.localWeakEquivalences_of_comp_of_right {J : Type u} [SmallCategory J]
    {S : MorphismProperty (J ⥤ SSet.{u})} {A B C : J ⥤ SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hg : SimplicialPresheaf.localWeakEquivalences S g)
    (hfg : SimplicialPresheaf.localWeakEquivalences S (f ≫ g)) :
    SimplicialPresheaf.localWeakEquivalences S f := fun Z hZ =>
  weakEquivalences_of_comp_of_left (hg Z hZ)
    (by rw [← mappingSpacePrecomp_comp]; exact hfg Z hZ)

/-- The local weak equivalences of Γ-spaces are more than the maps at which one localises: the
identity of the empty Γ-space is one, and it is none of the `t_{κ,ℓ}` or `τ`, whose targets are
representable. -/
theorem GammaObject.localWeakEquivalences_id_initial_and_not_localizingMaps :
    SimplicialPresheaf.localWeakEquivalences GammaObject.localizingMaps
        (𝟙 (⊥_ GammaObject SSet.{0})) ∧
      ¬ GammaObject.localizingMaps (𝟙 (⊥_ GammaObject SSet.{0})) := by
  refine ⟨SimplicialPresheaf.localWeakEquivalences_of_isIso _ _, fun h => ?_⟩
  obtain ⟨x⟩ := nonempty_target_of_localizingMaps _ h
  exact PEmpty.elim
    (((initial.to ((Functor.const FinPointed).obj emptySSet.{0})).app (of 0)).app (op ⦋0⦌) x)

end CategoryTheory
