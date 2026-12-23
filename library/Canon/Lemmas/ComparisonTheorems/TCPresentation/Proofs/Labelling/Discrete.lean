/-
Families of maps between algebras with constant ends and constant values are constant.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.CoCartesianEnds
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.LevelHom
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# Families of maps between algebras with fixed ends and fixed values at the places

Consider families of chains of transformations between maps of algebras of the powers of a
bicategory.  Each map has two ends, and each chain has its places.  A family is constant if its ends
and its values at the places are.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.atPlace`, `ComparisonTheorems.TCPresentation.atMapEnd`: the maps of
  multi-indices that pick a place of the chains and an end of a map.
* `ComparisonTheorems.TCPresentation.const_comp_eq_of_fixedEnds`: the families with constant ends and
  constant values are constant.
* `ComparisonTheorems.TCPresentation.exists_eq_const`: so are the simplices of the `Γ`-object of composite
  algebras.
-/

universe u v w w'

open CategoryTheory Simplicial MonoidalCategory Opposite Bicategory
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat Published2.DuskinNerve
open SSet (ι₀ ι₁)

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B] {k : SegalGamma} {L : SSet.{max v w w'}}
  {a c : SimplexCategory}

/-- The map of multi-indices that picks a place of the chains. -/
def atPlace (a b c : SimplexCategory) (i : Fin (c.len + 1)) :
    (![a, b, ⦋0⦌] : Fin (1 + 1 + 1) → SimplexCategory) ⟶ ![a, b, c] :=
  fun j => match j with
  | 0 => 𝟙 a
  | 1 => 𝟙 b
  | 2 => SimplexCategory.const ⦋0⦌ c i

/-- The map of multi-indices that picks an end of a map. -/
def atMapEnd (a c : SimplexCategory) (i : Fin 2) :
    (![a, ⦋0⦌, c] : Fin (1 + 1 + 1) → SimplexCategory) ⟶ ![a, ⦋1⦌, c] :=
  fun j => match j with
  | 0 => 𝟙 a
  | 1 => SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  | 2 => 𝟙 c

/-- Restriction along an isomorphism of one variable is injective. -/
theorem eq_of_whiskerRight_comp {X Y Z W : SSet.{u}} {f : X ⟶ Y} (hf : IsIso f)
    {g h : Y ⊗ W ⟶ Z} (e : f ▷ W ≫ g = f ▷ W ≫ h) : g = h :=
  (cancel_epi (f ▷ W)).1 e

section

variable (a b c : SimplexCategory) (i : Fin (c.len + 1))

/-- The restriction to a place does not change the shape of the algebras. -/
theorem isIso_overFunctor_atPlace : IsIso ((NDelta.overFunctor.{u} 1).map ((initFunctor 1).map
    ((takeFunctor (1 + 1) 1).map (atPlace a b c i)))) :=
  have : IsIso ((takeFunctor (1 + 1) 1).map (atPlace a b c i)) := (isIso_pi_iff _).2 fun j => by
    fin_cases j
    · exact inferInstanceAs (IsIso (𝟙 a))
    · exact inferInstanceAs (IsIso (𝟙 b))
  inferInstance

/-- The restriction to a place does not change the length of the chains of maps. -/
theorem isIso_stdSimplex_atPlace : IsIso (SSet.stdSimplex.{u}.map
    ((takeFunctor (1 + 1) 1).map (atPlace a b c i) (Fin.last 1))) :=
  Functor.map_isIso SSet.stdSimplex.{u} (𝟙 b)

/-- The restriction to a place does not change the shape of the maps to the base. -/
theorem isIso_chainDomainMap_atPlace : IsIso (chainDomainMap.{u} (atPlace a b c i)) :=
  have := isIso_overFunctor_atPlace a b c i
  have := isIso_stdSimplex_atPlace a b c i
  (asIso ((NDelta.overFunctor.{u} 1).map ((initFunctor 1).map
    ((takeFunctor (1 + 1) 1).map (atPlace a b c i)))) ⊗ᵢ asIso (SSet.stdSimplex.{u}.map
      ((takeFunctor (1 + 1) 1).map (atPlace a b c i) (Fin.last 1)))).isIso_hom

/-- The restriction to a place does not change the shape of the maps to the row. -/
theorem isIso_levelDomainMap_atPlace : IsIso (levelDomainMap.{u} k (atPlace a b c i)) :=
  have := isIso_overFunctor_atPlace a b c i
  have := isIso_stdSimplex_atPlace a b c i
  (whiskerLeftIso _ (asIso ((NDelta.overFunctor.{u} 1).map ((initFunctor 1).map
    ((takeFunctor (1 + 1) 1).map (atPlace a b c i))))) ⊗ᵢ asIso (SSet.stdSimplex.{u}.map
      ((takeFunctor (1 + 1) 1).map (atPlace a b c i) (Fin.last 1)))).isIso_hom

end

/-- The restriction to an end does not change the shape of the algebras. -/
theorem isIso_overFunctor_atMapEnd (a c : SimplexCategory) (i : Fin 2) :
    IsIso ((NDelta.overFunctor.{u} 1).map ((initFunctor 1).map
      ((takeFunctor (1 + 1) 1).map (atMapEnd a c i)))) :=
  have : IsIso ((initFunctor 1).map ((takeFunctor (1 + 1) 1).map (atMapEnd a c i))) :=
    (isIso_pi_iff _).2 fun j => by
      fin_cases j
      exact inferInstanceAs (IsIso (𝟙 a))
  inferInstance

/-- The inclusion at a vertex factors through a map that hits this vertex. -/
theorem exists_comp_tensorHom_eq {U A A' D D' : SSet.{u}} {f : A' ⟶ A} (hf : IsIso f) (d : D' ⟶ D)
    (v : D' _⦋0⦌) : ∃ s, s ≫ ((U ◁ f) ⊗ₘ d) = inclAt (U ⊗ A) (d.app _ v) := by
  refine ⟨U ◁ inv f ≫ inclAt _ v, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · simp [inclAt]
  · simp [inclAt]

/-- The inclusion of an end factors through the restriction to this end. -/
theorem exists_comp_levelDomainMap_atMapEnd (a c : SimplexCategory) (i : Fin 2) :
    ∃ s, s ≫ levelDomainMap.{u} k (atMapEnd a c i) =
      inclAt _ (SSet.stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) :=
  exists_comp_tensorHom_eq (isIso_overFunctor_atMapEnd.{u} a c i) _
    (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)

/-- The restriction to an end does not change the length of the chains. -/
theorem isIso_rows_map_atMapEnd (a c : SimplexCategory) (i : Fin 2) :
    IsIso ((rows B).map ((dropFunctor (1 + 1) 1).map (atMapEnd a c i)).op) :=
  have : IsIso ((dropFunctor (1 + 1) 1).map (atMapEnd a c i)) := (isIso_pi_iff _).2 fun j => by
    fin_cases j
    exact inferInstanceAs (IsIso (𝟙 c))
  inferInstance

/-- Maps that agree along a map agree along everything that factors through it. -/
theorem whiskerRight_comp_eq_of_comp_eq {X Y Z W P : SSet.{u}} {s : X ⟶ Y} {d : Y ⟶ Z} {j : X ⟶ Z}
    (hs : s ≫ d = j) {f g : Z ⊗ W ⟶ P} (e : d ▷ W ≫ f = d ▷ W ≫ g) :
    j ▷ W ≫ f = j ▷ W ≫ g := by
  subst hs
  simp [e]

/-- Restrictions of diagrams that are equal as maps to the nerve. -/
theorem comap_eq_of_comp_eq {K K' : SSet.{max v w w'}} {f g : K' ⟶ K} {X Y : Diagram K B}
    (h : f ≫ Diagram.homEquiv X = g ≫ Diagram.homEquiv Y) : X.comap f = Y.comap g :=
  Diagram.homEquiv.injective ((homEquiv_comap f X).trans (h.trans (homEquiv_comap g Y).symm))

section

variable {b : SimplexCategory} {x y : L ⟶ ((rowsAmbient (rows B) 1).obj k).obj (op ![a, b, c])}

/-- Families with the same value at a place have the same map to the base. -/
theorem levelBase_eq_of_atPlace {i : Fin (c.len + 1)}
    (h : x ≫ ((rowsAmbient (rows B) 1).obj k).map (atPlace a b c i).op =
      y ≫ ((rowsAmbient (rows B) 1).obj k).map (atPlace a b c i).op) :
    levelBase x = levelBase y := by
  have e := congrArg levelBase h
  rw [levelBase_map, levelBase_map] at e
  exact eq_of_whiskerRight_comp (isIso_chainDomainMap_atPlace a b c i) e

/-- Families with the same value at a place have the same diagram there. -/
theorem eval_eq_of_atPlace {H H' : Diagram (levelDomain 1 1 k ![a, b, c] ⊗ L) (Chains B c)}
    (hx : Diagram.homEquiv H = levelHom x) (hy : Diagram.homEquiv H' = levelHom y)
    {i : Fin (c.len + 1)}
    (h : x ≫ ((rowsAmbient (rows B) 1).obj k).map (atPlace a b c i).op =
      y ≫ ((rowsAmbient (rows B) 1).obj k).map (atPlace a b c i).op) :
    Chains.eval i H = Chains.eval i H' := by
  have e := congrArg levelHom h
  rw [levelHom_map, levelHom_map] at e
  have e' := eq_of_whiskerRight_comp (isIso_levelDomainMap_atPlace a b c i) e
  rw [← hx, ← hy] at e'
  have : Chains.reindex (SimplexCategory.const ⦋0⦌ c i) H =
      Chains.reindex (SimplexCategory.const ⦋0⦌ c i) H' := Diagram.homEquiv.injective e'
  exact congrArg (Chains.eval 0) this

end

/-- Families with the same end have the same diagram there. -/
theorem comap_eq_of_atMapEnd {x y : L ⟶ ((rowsAmbient (rows B) 1).obj k).obj (op ![a, ⦋1⦌, c])}
    {H H' : Diagram (levelDomain 1 1 k ![a, ⦋1⦌, c] ⊗ L) (Chains B c)}
    (hx : Diagram.homEquiv H = levelHom x) (hy : Diagram.homEquiv H' = levelHom y) {i : Fin 2}
    (h : x ≫ ((rowsAmbient (rows B) 1).obj k).map (atMapEnd a c i).op =
      y ≫ ((rowsAmbient (rows B) 1).obj k).map (atMapEnd a c i).op) :
    H.comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm i) ▷ L) =
      H'.comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm i) ▷ L) := by
  have := isIso_rows_map_atMapEnd (B := B) a c i
  obtain ⟨s, hs⟩ := exists_comp_levelDomainMap_atMapEnd (k := k) a c i
  have e := congrArg levelHom h
  rw [levelHom_map, levelHom_map, ← Category.assoc, ← Category.assoc, cancel_mono, ← hx, ← hy] at e
  exact comap_eq_of_comp_eq (whiskerRight_comp_eq_of_comp_eq hs e)

/-- A family of maps between algebras is constant if its values at the places and its ends are. -/
theorem const_comp_eq_of_fixedEnds {x : L ⟶ ((rowsAmbient (rows B) 1).obj k).obj (op ![a, ⦋1⦌, c])}
    {t₀ : L _⦋0⦌} (ht : ∀ t, Nonempty (SSet.Edge t₀ t))
    (h : ∀ i, (SSet.const t₀ ≫ x) ≫ ((rowsAmbient (rows B) 1).obj k).map (atPlace a _ c i).op =
      x ≫ ((rowsAmbient (rows B) 1).obj k).map (atPlace a _ c i).op)
    (h' : ∀ i, (SSet.const t₀ ≫ x) ≫ ((rowsAmbient (rows B) 1).obj k).map (atMapEnd a c i).op =
      x ≫ ((rowsAmbient (rows B) 1).obj k).map (atMapEnd a c i).op) : SSet.const t₀ ≫ x = x := by
  obtain ⟨H, hH⟩ := Diagram.homEquiv.surjective (levelHom x)
  have hH' : Diagram.homEquiv (H.comap (levelDomain 1 1 k ![a, ⦋1⦌, c] ◁
      (SSet.const t₀ : L ⟶ L))) = levelHom ((SSet.const t₀ : L ⟶ L) ≫ x) :=
    (homEquiv_comap _ H).trans ((congrArg (_ ≫ ·) hH).trans (levelHom_comp _ x).symm)
  have hp (i : Fin (c.len + 1)) := eval_eq_of_atPlace hH' hH (h i)
  have he (i : Fin 2) := comap_eq_of_atMapEnd hH' hH (h' i)
  refine levelHom_ext ?_ (levelBase_eq_of_atPlace (h 0))
  have := Chains.eq_comap_fst (H := H)
    (Z := fun i => (Chains.eval i H).comap (inclAt _ t₀)) (fun i => (hp i).symm)
    (M := (H.comap (ι₀ ▷ L)).comap (inclAt _ t₀)) (he 0).symm
    (N := (H.comap (ι₁ ▷ L)).comap (inclAt _ t₀)) (he 1).symm ht
  exact hH'.symm.trans ((congrArg Diagram.homEquiv this.symm).trans hH)

variable {π : rows B ⟶ (Functor.const _).obj NFin.{max v w w'}}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max v w w'} (1 + 1 + 1)} {ι : Y ⟶ rowsAmbient (rows B) 1}
  {K : Fin (1 + 1 + 1) → SimplexCategory}

/-- Restrictions of families of chains of composite algebras are restrictions of families. -/
theorem comp_map_eq_of_comp_map_eq {z z' : L ⟶ (Y.obj k).obj (op K)}
    {K' : Fin (1 + 1 + 1) → SimplexCategory} {f : K' ⟶ K}
    (h : z ≫ (Y.obj k).map f.op = z' ≫ (Y.obj k).map f.op) :
    (z ≫ (ι.app k).app (op K)) ≫ ((rowsAmbient (rows B) 1).obj k).map f.op =
      (z' ≫ (ι.app k).app (op K)) ≫ ((rowsAmbient (rows B) 1).obj k).map f.op := by
  simp only [Category.assoc, ← (ι.app k).naturality]
  exact congrArg (· ≫ (ι.app k).app (op K')) h

/-- A simplex of the space of chains of transformations between maps of composite algebras is
constant if its values at the places and its ends are. -/
theorem exists_eq_const (hι : IsAlgRowsEmbedding π ι) (hK : K 1 = ⦋1⦌) {p : ℕ}
    {z : Δ[p] ⟶ (Y.obj k).obj (op K)}
    (h : ∀ {K'} (f : K' ⟶ K), K' 2 = ⦋0⦌ → ∃ v, z ≫ (Y.obj k).map f.op = SSet.const v)
    (h' : ∀ {K'} (f : K' ⟶ K), K' 1 = ⦋0⦌ → ∃ v, z ≫ (Y.obj k).map f.op = SSet.const v) :
    ∃ v, z = SSet.const v := by
  obtain ⟨a, c, rfl⟩ : ∃ a c, K = ![a, ⦋1⦌, c] :=
    ⟨K 0, K 2, funext fun i => by fin_cases i <;> first | rfl | exact hK⟩
  have := (hι k ![a, ⦋1⦌, c]).1
  let t₀ : (Δ[p] : SSet.{max v w w'}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hc {K'} {f : K' ⟶ ![a, ⦋1⦌, c]} (h : ∃ v, z ≫ (Y.obj k).map f.op = SSet.const v) :
      (SSet.const t₀ ≫ z) ≫ (Y.obj k).map f.op = z ≫ (Y.obj k).map f.op := by
    obtain ⟨v, hv⟩ := h
    rw [Category.assoc, hv]
    rfl
  have hz : (SSet.const t₀ : Δ[p] ⟶ Δ[p]) ≫ z = z := by
    refine (cancel_mono ((ι.app k).app (op ![a, ⦋1⦌, c]))).1 ((Category.assoc _ _ _).trans ?_)
    refine const_comp_eq_of_fixedEnds (fun t => ?_) (fun i => ?_) fun i => ?_
    · obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
      exact ⟨stdEdge (Fin.zero_le i)⟩
    · exact (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
        (comp_map_eq_of_comp_map_eq (hc (h (atPlace a _ c i) rfl)))
    · exact (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
        (comp_map_eq_of_comp_map_eq (hc (h' (atMapEnd a c i) rfl)))
  exact ⟨_, hz.symm.trans (SSet.const_comp _ _)⟩

end ComparisonTheorems.TCPresentation
