import Canon.Lemmas.DerivedGeometry.DG.TupleProjection
import Canon.Lemmas.DerivedGeometry.SimplicialModules.LevelLift

/-!
# The members of a tuple of dg modules

A tuple of dg modules maps over each `ρ^i` to its member at the position `i`.  For semifree
modules this map is a lift, and a map into a tuple is the same as one family of maps into its
members.

## Main definitions and results

* `DerivedGeometry.ModuleTuple.member`, `DerivedGeometry.ModuleTuple.projHom`.
* `DerivedGeometry.ModuleTuple.isLevelLift_projHom`: the projections are lifts.
* `DerivedGeometry.ModuleTuple.existsUnique_comp_projHom`: maps into a tuple are families of
  maps into its members.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleTuple

variable {k : Type u} [CommRing k]

/-- A multilinear map whose values on the tuples of generators are the generators is a lift. -/
theorem isLevelLift_of_genTuple {A B : CommDGAlgCat.{u} k} {n m : FinPtd.{u}}
    {P : Fin n.card → SemifreeModule A.obj} {Q : Fin m.card → SemifreeModule B.obj}
    (ε : (⟨A, n, fun a => (P a).toDGModule⟩ : ModuleTuple.{u} k) ⟶
      ⟨B, m, fun j => (Q j).toDGModule⟩)
    (e : ∀ j, (Q j).basis ≃ Gens P (fibre ε.indexHom j))
    (he : ∀ j b, (ε.maps j).value (genTuple (M := P) (e j b)) = (Q j).gen b) :
    IsLevelLift ε := by
  obtain ⟨φ, α, f₀⟩ := ε
  intro Z ψ β h h₁ h₂
  obtain ⟨a, γ, F⟩ := h
  obtain rfl : a = φ ≫ ψ := h₁
  obtain rfl : γ = α ≫ β := h₂
  choose G hG huniq using fun l => existsUnique_comp_eq (ψ := ψ.hom) (M₀ := P)
    (Y := Q) f₀ e he (isPreimage_fibre α β l) (F l)
  refine ⟨⟨ψ, β, G⟩, ⟨rfl, rfl, ?_⟩, ?_⟩
  · refine Hom.ext rfl rfl fun l x => ?_
    have := congrArg (fun K : MultilinearMap _ _ _ _ => K.toFun x) (hG l)
    exact this
  · rintro ⟨ψ', β', G'⟩ ⟨hψ, hβ, hcomp⟩
    obtain rfl : ψ' = ψ := hψ
    obtain rfl : β' = β := hβ
    have : G' = G := funext fun l => huniq l (G' l) (MultilinearMap.ext fun x => by
      have := congrArg (fun K : Hom _ _ => (K.maps l).toFun x) hcomp
      exact this)
    subst this
    rfl

variable (X : ModuleTuple.{u} k) (i : Fin X.index.card)

/-- The member of a tuple at a position, as a tuple with one position. -/
abbrev member : ModuleTuple.{u} k := ⟨X.alg, FinPtd.of 1, fun _ => X.obj i⟩

/-- The positions over the point of the map `ρ^i`. -/
theorem fibre_rhoHom (j : Fin 1) : fibre (FinPtd.rho.{u} X.index.card i) j = {i} :=
  DerivedGeometry.fibre_rho X.index.card i j

/-- The projection of a tuple to a member. -/
def projHom : X ⟶ X.member i :=
  ⟨𝟙 _, FinPtd.rho.{u} X.index.card i, fun j => MultilinearMap.proj X.obj i _ (X.fibre_rhoHom i j)⟩

variable {X}

/-- The projection of a tuple of semifree modules to a member is a lift. -/
theorem isLevelLift_projHom (hX : ∀ a, ∃ P : SemifreeModule X.alg.obj, X.obj a = P.toDGModule) :
    IsLevelLift (X.projHom i) := by
  obtain ⟨A, n, M⟩ := X
  choose P hP using show ∀ a : Fin n.card, ∃ P : SemifreeModule A.obj, M a = P.toDGModule from hX
  clear hX
  obtain rfl : M = fun a => (P a).toDGModule := funext hP
  let T : ModuleTuple.{u} k := ⟨A, n, fun a => (P a).toDGModule⟩
  refine isLevelLift_of_genTuple (P := P) (Q := fun _ : Fin 1 => P i) (T.projHom i)
    (fun j => gensSingleEquiv P i (T.fibre_rhoHom i j)) fun j b => DGModule.Homog.ext ?_ ?_
  · refine (Finset.sum_congr (T.fibre_rhoHom i j) fun _ _ => rfl).trans
      ((Finset.sum_singleton _ i).trans ?_)
    exact congrArg DGModule.Homog.degree (genTuple_gensSingleEquiv P i (T.fibre_rhoHom i j) b)
  · exact (congrArg DGModule.Homog.val
      (genTuple_gensSingleEquiv P i (T.fibre_rhoHom i j) b) :)

/-- The positions over the point of a pointed map followed by `ρ^i` are those over `i`. -/
theorem fibre_comp_rho {n : FinPtd.{u}} (α : n ⟶ X.index) (j : Fin 1) :
    fibre (α ≫ FinPtd.rho.{u} X.index.card i : n ⟶ FinPtd.of 1) j = fibre α i := by
  ext a
  rw [mem_fibre, mem_fibre]
  change (α a).bind (FinPtd.rho.{u} X.index.card i) = some j ↔ α a = some i
  rcases α a with _ | y
  · simp
  · change (if y = i then some (0 : Fin 1) else none) = some j ↔ some y = some i
    split_ifs with h <;> simp [h, eq_iff_true_of_subsingleton]

/-- The values of a map followed by a projection are those of the map. -/
theorem comp_projHom_maps {Z : ModuleTuple.{u} k} (g : Z ⟶ X) (j : Fin 1)
    (x : ∀ a, (Z.obj a).Homog) :
    ((g ≫ X.projHom i).maps j).toFun x = (g.maps i).toFun x := by
  change ((crossing _ _ _).negOnePow : ℤ) • (g.maps i).toFun x = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro a ha b hb ⟨-, i', i'', hi, hi', h⟩
  have key : ∀ c, c ∈ fibre (g.indexHom ≫ FinPtd.rho.{u} X.index.card i :
      Z.index ⟶ FinPtd.of 1) j → g.indexHom c = some i := fun c hc =>
    mem_fibre.1 ((fibre_comp_rho i g.indexHom j) ▸ hc)
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

/-- A multilinear map with the same inputs. -/
abbrev changeInputs {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ} {M : Fin p → DGModule A}
    {S T : Finset (Fin p)} {N : DGModule B} (h : S = T) (f : MultilinearMap φ M S N) :
    MultilinearMap φ M T N :=
  h ▸ f

/-- A multilinear map with the same inputs has the same values. -/
theorem changeInputs_toFun {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ} {M : Fin p → DGModule A}
    {S T : Finset (Fin p)} {N : DGModule B} (h : S = T) (f : MultilinearMap φ M S N)
    (x : ∀ a, (M a).Homog) : (changeInputs h f).toFun x = f.toFun x := by
  subst h
  rfl

/-- Maps into a tuple are determined by their composites with the projections. -/
theorem hom_ext_projHom {Z : ModuleTuple.{u} k} {f g : Z ⟶ X} (hA : f.algHom = g.algHom)
    (hI : f.indexHom = g.indexHom) (h : ∀ i, f ≫ X.projHom i = g ≫ X.projHom i) : f = g := by
  refine Hom.ext hA hI fun j x => ?_
  rw [← comp_projHom_maps j f 0 x, ← comp_projHom_maps j g 0 x, h j]

/-- A family of maps to the members, over one map of algebras and the composites of one pointed
map, comes from exactly one map into the tuple. -/
theorem existsUnique_comp_projHom {Z : ModuleTuple.{u} k} (φ : Z.alg ⟶ X.alg)
    (α : Z.index ⟶ X.index) (g : ∀ i, Z ⟶ X.member i) (hA : ∀ i, (g i).algHom = φ)
    (hI : ∀ i, (g i).indexHom = α ≫ FinPtd.rho.{u} X.index.card i) :
    ∃! f : Z ⟶ X, f.algHom = φ ∧ f.indexHom = α ∧ ∀ i, f ≫ X.projHom i = g i := by
  have hF : ∀ i, ∃ F : MultilinearMap φ.hom Z.obj (fibre α i) (X.obj i),
      ∀ x, F.toFun x = ((g i).maps 0).toFun x := fun i => by
    have hA' := hA i
    have hI' := hI i
    generalize g i = gi at hA' hI' ⊢
    obtain ⟨a, γ, F⟩ := gi
    obtain rfl : a = φ := hA'
    obtain rfl : γ = α ≫ FinPtd.rho.{u} X.index.card i := hI'
    exact ⟨changeInputs (fibre_comp_rho i α 0) (F 0), fun x => changeInputs_toFun _ _ x⟩
  choose F hF using hF
  have h₁ : ∀ i, (⟨φ, α, F⟩ : Z ⟶ X) ≫ X.projHom i = g i := fun i => by
    refine Hom.ext ?_ (hI i).symm fun j x => ?_
    · exact (Category.comp_id _).trans (hA i).symm
    · rw [comp_projHom_maps]
      obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
      exact hF i x
  exact ⟨⟨φ, α, F⟩, ⟨rfl, rfl, h₁⟩, fun f ⟨hf, hf', hf''⟩ =>
    hom_ext_projHom hf hf' fun i => (hf'' i).trans (h₁ i).symm⟩

end DerivedGeometry.ModuleTuple
