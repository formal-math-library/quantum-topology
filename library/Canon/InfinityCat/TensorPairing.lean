import Canon.InfinityCat.LeftModuleFamily
import Canon.InfinityCat.ModuleTensorProduct

/-!
# The pairing `(m, N) ↦ N ⊗ m` of left modules with objects of a module

Let `q` be a symmetric monoidal infinity-category, `A` an associative algebra in it and
`(s, r)` a module over `q`.  A left `A`-module `N` in `q` and an object `m` of the module give
the left `A`-module `N ⊗ m` in the module, the algebra acting through `N`.  This is a functor on the
two-sided bar construction, which sends `(m, c₁, …, cₙ, N)` to `N ⊗ c₁ ⊗ … ⊗ cₙ ⊗ m`.  First `N`
and `m` are combined to the family `(c, A, …, A, N, m)`, in which `N` is an ordinary point that
takes the steps: this is the limit of `N` and `m` over their common objects `c` of `q`.  Then `N`
and after it the objects `c` act on `m`, along coCartesian edges.

## Main definitions

* `InfinityCat.HasLimitSquares h F G φ e`: the family `F` is the limit of `G` and the sources of `e`
  over their targets.
* `InfinityCat.IsLimitFamily h N m t F`: the family `F` is the limit `(c, A, …, A, N, m)`.
* `InfinityCat.IsTensorPairing h A Q`: the functor `Q` on the bar construction is the pairing.
* `InfinityCat.TensorPairing q s r A`: the functor out of the tensor product over `q` that the
  pairing gives.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace MarkedPos

/-- The first marked point becomes a further, last ordinary point and the second one the marked
point. -/
def promote {n : ℕ} (x : MarkedPos (Fin 2) n) : MarkedPos Unit (n + 1) :=
  Option.map (Sum.elim (fun a => if a = 0 then .inr (Fin.last n) else .inl ())
    fun i => .inr i.castSucc) x

/-- The map obtained by making the first marked point ordinary. -/
def promoteMap {m n : ℕ} (f : Fin m → MarkedPos (Fin 2) n) :
    Fin (m + 1) → MarkedPos Unit (n + 1) :=
  Fin.lastCases (elem (Fin.last n)) fun i => (f i).promote

/-- Making the first marked point ordinary respects composition. -/
theorem promoteMap_comp {k m n : ℕ} (f : Fin k → MarkedPos (Fin 2) m)
    (g : Fin m → MarkedPos (Fin 2) n)
    (i : Fin (k + 1)) : promoteMap (comp f g) i = (promoteMap f i).bind (promoteMap g) := by
  induction i using Fin.lastCases with
  | last => simp [promoteMap, bind]
  | cast j =>
    rcases h : f j with _ | b | l
    · simp [promoteMap, comp, h, bind, promote]
    · fin_cases b <;> simp [promoteMap, comp, h, bind, promote]
    · simp [promoteMap, comp, h, bind, promote]

/-- The last point is sent to `x`, the others to themselves. -/
def sendLast {n : ℕ} (x : MarkedPos Unit n) : Fin (n + 1) → MarkedPos Unit n :=
  Fin.lastCases x elem

/-- Forgetting the point made from the first marked one commutes with the maps. -/
theorem promoteMap_bind_base {m n : ℕ} (f : Fin m → MarkedPos (Fin 2) n) (i : Fin (m + 1)) :
    (promoteMap f i).bind (sendLast base) =
      (sendLast base i).bind fun j => (f j).relabel NMarked.keepSnd := by
  induction i using Fin.lastCases with
  | last => simp [promoteMap, sendLast, bind]
  | cast j =>
    rcases h : f j with _ | b | l
    · simp [promoteMap, sendLast, h, bind, promote, relabel]
    · fin_cases b <;> simp [promoteMap, sendLast, h, bind, promote, relabel, NMarked.keepSnd]
    · simp [promoteMap, sendLast, h, bind, promote, relabel]

/-- Sending the point made from the first marked one to the marked point commutes with the
maps. -/
theorem promoteMap_bind_marked {m n : ℕ} (f : Fin m → MarkedPos (Fin 2) n) (i : Fin (m + 1)) :
    (promoteMap f i).bind (sendLast (marked ())) =
      (sendLast (marked ()) i).bind fun j => (f j).relabel NMarked.keepBoth := by
  induction i using Fin.lastCases with
  | last => simp [promoteMap, sendLast, bind]
  | cast j =>
    rcases h : f j with _ | b | l
    · simp [promoteMap, sendLast, h, bind, promote, relabel]
    · fin_cases b <;> simp [promoteMap, sendLast, h, bind, promote, relabel, NMarked.keepBoth]
    · simp [promoteMap, sendLast, h, bind, promote, relabel]

/-- The second block of points is sent to the base point. -/
def fstPartPos (κ : Type) (a b : ℕ) : Fin (a + b) → MarkedPos κ a :=
  Fin.addCases elem fun _ => base

/-- Forgetting the second block commutes with the maps when the point to which it is glued is
forgotten. -/
theorem sumMap_bind_fstPartPos {ι κ : Type} {a b c d : ℕ} (x : ι) (φ : ι → Option κ)
    (hx : φ x = none) (f : Fin a → MarkedPos ι c) (g : Fin b → MarkedPos Unit d)
    (i : Fin (a + b)) :
    ((sumMap x f g i).relabel φ).bind (fstPartPos κ c d) =
      (fstPartPos κ a b i).bind fun j => (f j).relabel φ := by
  induction i using Fin.addCases with
  | left i =>
    rcases h : f i with _ | y | j
    · simp [sumMap, fstPartPos, h, bind, mapElem, relabel]
    · cases hy : φ y <;> simp [sumMap, fstPartPos, h, hy, bind, mapElem, relabel]
    · simp [sumMap, fstPartPos, h, bind, mapElem, relabel]
  | right k => rcases h : g k with _ | y | j <;>
      simp [sumMap, fstPartPos, h, hx, bind, mapElem, relabel]

end MarkedPos

namespace MarkedFin

/-- The functor that makes the first marked point a further, last ordinary point. -/
def promote : MarkedFin.{u} (Fin 2) ⥤ MarkedFin.{u} Unit where
  obj x := of (x.card + 1)
  map f := MarkedPos.promoteMap f
  map_id _ := funext (Fin.lastCases Fin.lastCases_last fun j => Fin.lastCases_castSucc j)
  map_comp f g := funext fun i => MarkedPos.promoteMap_comp f g i

/-- Forget the point made from the first marked one. -/
def forgetPromoted : promote.{u} ⟶ relabel NMarked.keepSnd where
  app x := MarkedPos.sendLast (n := x.card) .base
  naturality _ _ f := funext fun i => MarkedPos.promoteMap_bind_base f i

/-- Let the point made from the first marked one act on the marked point. -/
def mergePromoted : promote.{u} ⟶ relabel NMarked.keepBoth where
  app x := MarkedPos.sendLast (n := x.card) (.marked ())
  naturality _ _ f := funext fun i => MarkedPos.promoteMap_bind_marked f i

/-- Forget the steps glued to the first marked point, once that point is forgotten. -/
def forgetStepsRight :
    addSteps.{u} (0 : Fin 2) ⋙ relabel NMarked.keepSnd ⟶
      CategoryTheory.Prod.fst _ _ ⋙ relabel NMarked.keepSnd where
  app x := MarkedPos.fstPartPos Unit x.1.card (cut.obj x.2).card
  naturality _ _ f := funext fun i =>
    MarkedPos.sumMap_bind_fstPartPos (0 : Fin 2) NMarked.keepSnd rfl f.1 (cut.map f.2) i

end MarkedFin

variable {V M : SSet.{u}}

section Pairs

variable (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

/-- The left `A`-modules in `q`, that is in `q` as a module over itself. -/
noncomputable abbrev algebraModules : SSet.{u} :=
  leftModuleFamily q (selfModule.toBase q) (selfModule.toAlgebra q) A

namespace algebraModules

/-- The evaluation of the left modules in `q`. -/
noncomputable def evaluation : NDelta.{u} 1 ⊗ algebraModules q A ⟶
    selfModule q ⊗ ((ihom (Δ[1] : SSet.{u})).obj V ⊗ (ihom (Δ[1] : SSet.{u})).obj V) :=
  leftModuleFamily.evaluation q (selfModule.toBase q) (selfModule.toAlgebra q) A

/-- The edge that forgets the marked entry of a left module in `q`. -/
noncomputable def markedEdge :
    NDelta.{u} 1 ⊗ algebraModules q A ⟶ (ihom (Δ[1] : SSet.{u})).obj V :=
  evaluation q A ≫ fst _ _ ≫ selfModule.arrow q

/-- The edge from the family of a left module in `q` to its coefficients. -/
noncomputable def coefficientEdge :
    NDelta.{u} 1 ⊗ algebraModules q A ⟶ (ihom (Δ[1] : SSet.{u})).obj V :=
  evaluation q A ≫ snd _ _ ≫ snd _ _

end algebraModules

/-- The two-sided bar construction `M ×_V LMod_A` over the monoidal infinity-category underlying
`q`, which acts on the module `M` from the right and on the left `A`-modules in `q` from the left.
An object over `[n]` is a sequence `(m, c₁, …, cₙ, N)` of an object of `M`, objects of `q` and a
left `A`-module. -/
noncomputable abbrev pairingBar (h : r ≫ q = s ≫ NMarked.collapse) : SSet.{u} :=
  pullback (rightRestrictionToMonoidal q s r h)
    (commutativeModuleRestrictionToMonoidal q _ _
      (leftModuleFamily.toAlgebra_comp q (selfModule.toBase q) (selfModule.toAlgebra q) A))

namespace pairingBar

variable {q s r} (h : r ≫ q = s ≫ NMarked.collapse)

/-- The left module of a sequence. -/
noncomputable def module : pairingBar q s r A h ⟶ algebraModules q A :=
  pullback.snd _ _ ≫ pullback.fst _ _

/-- The object of the module in a sequence. -/
noncomputable def object : pairingBar q s r A h ⟶ M :=
  pullback.fst _ _ ≫ pullback.fst _ _

/-- The interval `[n]` over which a sequence lies. -/
noncomputable def interval : pairingBar q s r A h ⟶ NDelta.{u} 1 :=
  barToBase (associativeMonoidal q) _ _

/-- The set of the steps of the interval with two marked points, for the left module and for the
object of the module: the steps before the image of a map of intervals act on the object, those
after it on the left module. -/
noncomputable def set : pairingBar q s r A h ⟶ NMarked.{u} (Fin 2) :=
  interval A h ≫ NMarked.cutBetween ≫ NMarked.relabel NMarked.otherPoint

end pairingBar

/-- There are natural coCartesian edges from the family `F` to the family `G` of objects of a module
`(s, r)`, over the maps `φ` of marked sets and with the images `e` in `V`. -/
def HasCoCartesianEdges {K : SSet.{u}} (F G : K ⟶ M)
    (φ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit))
    (e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V) : Prop :=
  ∃ ε : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M,
    (∀ x : K _⦋0⦌, IsCoCartesianEdge s (ihomEdge (ε.app _ x))) ∧
      ε ≫ arrowEnd M 0 = F ∧ ε ≫ arrowEnd M 1 = G ∧
      ε ≫ (ihom (Δ[1] : SSet.{u})).map s = φ ∧ ε ≫ (ihom (Δ[1] : SSet.{u})).map r = e

end Pairs

variable {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- Let `F` and `G` be families of objects of a module and `e` edges of `V` from the images of `F`
to those of `G`.  There are natural squares
```
   F  ⟶  G
   ↓      ↓
  r F ⟶ r G
```
over the maps `φ` of marked sets, with the lower row `e`, that are limit squares relative to the
marked sets: their upper edges are Cartesian over the fibre product of `V` with the marked sets. -/
def HasLimitSquares (h : IsCommutativeModule q s r) {K : SSet.{u}} (F G : K ⟶ M)
    (φ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit))
    (e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V) : Prop :=
  ∃ ε : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M,
    (∀ x : K _⦋0⦌, IsCoCartesianEdge (opFunctor.map (pullback.lift r s h.comp_eq))
      (opObjEquiv.symm (ihomEdge (ε.app _ x)))) ∧
      ε ≫ arrowEnd M 0 = F ∧ ε ≫ arrowEnd M 1 = G ∧
      ε ≫ (ihom (Δ[1] : SSet.{u})).map s = φ ∧ ε ≫ (ihom (Δ[1] : SSet.{u})).map r = e

/-- Let `N` be left `A`-modules in `q` and `m` objects of the module with the same objects `c` of
`q`, over the sets `t` with two marked points.  The family `F` is *the limit* `(c, A, …, A, N, m)`
of `N` and `m` over `c`: with a family `G = (c, A, …, A, m)` the squares
```
         F         ⟶       G       ⟶ m
         ↓                  ↓          ↓
  (c, A, …, A, N)  ⟶  (c, A, …, A) ⟶ c
```
are limit squares relative to the marked sets.  The lower row are the edges of `N` in `V`. -/
def IsLimitFamily (h : IsCommutativeModule q s r)
    {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌} {K : SSet.{u}}
    (N : K ⟶ algebraModules q A) (m : K ⟶ M) (t : K ⟶ NMarked.{u} (Fin 2))
    (F : NDelta.{u} 1 ⊗ K ⟶ M) : Prop :=
  ∃ G : NDelta.{u} 1 ⊗ K ⟶ M,
    HasLimitSquares h F G
        ((NDelta.{u} 1 ◁ t) ≫
          nervePairArrow (Functor.whiskerLeft (MarkedFin.addSteps 0) MarkedFin.forgetPromoted))
        ((NDelta.{u} 1 ◁ N) ≫ algebraModules.markedEdge q A) ∧
      HasLimitSquares h G (snd _ _ ≫ m)
        ((NDelta.{u} 1 ◁ t) ≫ nervePairArrow MarkedFin.forgetStepsRight)
        ((NDelta.{u} 1 ◁ N) ≫ algebraModules.coefficientEdge q A)

/-- Let `(s, r)` be a module `M` over a symmetric monoidal infinity-category `q` and `A` an
associative algebra in `q`.  A functor `Q` from the two-sided bar construction `M ×_V LMod_A` to the
left `A`-modules in `M` is *the pairing* `(m, c₁, …, cₙ, N) ↦ N ⊗ c₁ ⊗ … ⊗ cₙ ⊗ m`, *with `A` acting
through* `N`, if its values arise from the limits `(c, A, …, A, N, m)` when `N` and after it the
objects `c` act on `m`: for a functor `P` with values `(c, N ⊗ m)`, which keeps the edges of `N` to
`A` and to `c`, natural coCartesian edges lead from the limits to the values of `P` and from these
to the values of `Q`, where all steps act.

See more: lurie-ha p.735 ; lurie-ha p.736
Convention: the base is commutative; modules are left modules, so the pairing is written in the order `(N, m)`, the reverse of the source's; the functor is pinned up to natural equivalence by the coCartesian edges that define it on a choice of the families, of those with the same images in `V`; the source's `q`-limit square is composed of two and given by its inert edges, which are Cartesian over `V` and the marked sets. -/
def IsTensorPairing (h : IsCommutativeModule q s r)
    (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)
    (Q : pairingBar q s r A h.comp_eq ⟶
      (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u})) : Prop :=
  ∃ P : pairingBar q s r A h.comp_eq ⟶ leftModuleFamily q s r A,
    (P ≫ leftModuleFamily.toBase q s r A =
        pairingBar.set A h.comp_eq ≫ NMarked.relabel NMarked.keepBoth ∧
      P ≫ leftModuleFamily.toAlgebra q s r A =
        pairingBar.module A h.comp_eq ≫ leftModuleFamily.toAlgebra q _ _ A ∧
      (NDelta.{u} 1 ◁ P) ≫ leftModuleFamily.evaluation q s r A ≫ snd _ _ =
        (NDelta.{u} 1 ◁ pairingBar.module A h.comp_eq) ≫ algebraModules.evaluation q A ≫ snd _ _) ∧
    (∃ F, IsLimitFamily h (pairingBar.module A h.comp_eq) (pairingBar.object A h.comp_eq)
        (pairingBar.set A h.comp_eq) F ∧
      HasCoCartesianEdges s r F
        ((NDelta.{u} 1 ◁ P) ≫ leftModuleFamily.evaluation q s r A ≫ fst _ _)
        ((NDelta.{u} 1 ◁ pairingBar.set A h.comp_eq) ≫
          nervePairArrow (Functor.whiskerLeft (MarkedFin.addSteps 0) MarkedFin.mergePromoted))
        ((NDelta.{u} 1 ◁ pairingBar.module A h.comp_eq) ≫ algebraModules.markedEdge q A)) ∧
    ∃ H : pairingBar q s r A h.comp_eq ⊗ Δ[1] ⟶ leftModuleFamily q s r A,
      H ≫ leftModuleFamily.toBase q s r A =
          pairingBar.interval A h.comp_eq ▷ Δ[1] ≫ NMarked.absorbSteps ∧
        ι₀ ≫ H = P ∧ ι₁ ≫ H = Q ≫ Subcomplex.ι _ ∧
        ∀ x, IsCoCartesianEdge (leftModuleFamily.toBase q s r A)
          (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))

/-- The functor `LMod_A ⊗_V M ⟶ LMod_A(M)`, `(N, m) ↦ N ⊗ m`, from the tensor product over `q` of
the left `A`-modules in `q` and the module `M = (s, r)`, as a functor of pairs that is linear in
each variable: its balanced value, on the two-sided bar construction, is the *pairing* in the sense
of `IsTensorPairing`, so that `A` acts through `N`.

See more: lurie-ha p.735 ; lurie-ha p.736
Convention: a functor out of the relative tensor product is given by a functor of pairs that is linear in each variable; the base is commutative; modules are left modules, so the pairing is written in the order `(N, m)`, the reverse of the source's; the functor is pinned up to natural equivalence by the coCartesian edges that define it on a choice of the families, of those with the same images in `V`; the source's `q`-limit square is composed of two and given by its inert edges, which are Cartesian over `V` and the marked sets. -/
structure TensorPairing (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
    (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) where
  /-- The maps `(s, r)` are a module over `q`. -/
  isCommutativeModule : IsCommutativeModule q s r
  /-- The functor of pairs. -/
  map : modulePairs
      (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
      (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A) s r ⟶
    leftModuleFamily q s r A
  /-- Its balanced value is the pairing. -/
  isTensorPairing : ∃ Q, modulePairs.IsBalancedValue q _ _ s r (leftModuleFamily.toBase q s r A)
      (leftModuleFamily.toAlgebra_comp q _ _ A) isCommutativeModule.comp_eq map Q ∧
    IsTensorPairing isCommutativeModule A Q
  /-- It lies over `q`. -/
  map_toAlgebra : map ≫ leftModuleFamily.toAlgebra q s r A = bilinearDomain.toAlgebra _ _ s r
  /-- It lies over merging the two marked points. -/
  map_toBase : map ≫ leftModuleFamily.toBase q s r A =
    bilinearDomain.toBase _ _ s r ≫ NMarked.relabel NMarked.keepBoth
  /-- It is linear in each variable. -/
  isCoCartesianEdge_map : ∀ e, IsCoCartesianEdge (bilinearDomain.toBase _ _ s r) e →
    IsCoCartesianEdge (leftModuleFamily.toBase q s r A) (map.app _ e)

end InfinityCat
