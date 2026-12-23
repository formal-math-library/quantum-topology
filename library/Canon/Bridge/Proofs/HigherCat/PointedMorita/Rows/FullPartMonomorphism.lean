/-
Inclusions of full parts are homotopy monomorphisms on cores of maps.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FullEssential
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.MonomorphismLifting
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ObjectComponents

/-!
# Full parts and cores of maps

A full part of a quasicategory which is closed under equivalence gives a union of components of
the core of the maps out of any simplicial set.  Every full part is equivalent to its closure, so
the inclusion of any full part is a homotopy monomorphism of cores of maps.

## Main results

* `HigherCat.Bridge.fibration_coreMap_fullSubcomplex_ι`
* `HigherCat.Bridge.isHomotopyPullback_diag_core_fullSubcomplex_ι`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits HomotopicalAlgebra
  SSet.modelCategoryQuillen
open MonoidalClosed (curry uncurry)
open CartesianMonoidalCategory (fst snd lift)

namespace HigherCat.Bridge

variable {X : SSet.{u}} [SSet.Quasicategory X]

/-- A full part closed under equivalence gives a union of components of the core of maps. -/
theorem fibration_coreMap_fullSubcomplex_ι (P : X _⦋0⦌ → Prop)
    (hP : ∀ {x y : X _⦋0⦌} (e : SSet.Edge x y), SSet.IsEquivalenceEdge_o e → (P x ↔ P y))
    (K : SSet.{u}) : Fibration (SSet.coreMap ((ihom K).map (X.fullSubcomplex_o P).ι)) := by
  let T := X.fullSubcomplex_o P
  have := SSet.quasicategory_fullSubcomplex (X := X) P
  rw [fibration_iff]
  intro A B j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨N, hi⟩ := hj
  cases hi with
  | mk i => ?_
  refine ⟨fun {a b} sq => ?_⟩
  let ψ : K ⊗ Δ[N + 1] ⟶ X := uncurry (b ≫ (SSet.core _).ι)
  have hedge : ∀ (k : K _⦋0⦌) (c : (Δ[N + 1] : SSet.{u}) _⦋1⦌),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (ψ.app _ (K.σ 0 k, c))) := fun k c =>
    isEquivalenceEdge_uncurry_app b k c
  have hle : ∀ (k : K _⦋0⦌) (r r' : Fin (N + 2)), r ≤ r' →
      (P (ψ.app _ (k, SSet.stdSimplex.obj₀Equiv.symm r)) ↔
        P (ψ.app _ (k, SSet.stdSimplex.obj₀Equiv.symm r'))) := fun k r r' h => by
    let c : (Δ[N + 1] : SSet.{u}) _⦋1⦌ :=
      SSet.stdSimplex.objMk ⟨![r, r'], by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all⟩
    have key : ∀ (l : Fin 2) (s : Fin (N + 2)),
        (![r, r'] : Fin 2 → Fin (N + 2)) (l.succAbove 0) = s →
          X.δ l (ψ.app _ (K.σ 0 k, c)) = ψ.app _ (k, SSet.stdSimplex.obj₀Equiv.symm s) :=
        fun l s hs => by
      refine (SSet.δ_naturality_apply ψ l ((K.σ 0 k, c) : (K ⊗ Δ[N + 1]) _⦋1⦌)).symm.trans
        (congrArg (ψ.app _) (Prod.ext ?_ ?_))
      · exact (K.map_comp_apply _ _ k).symm.trans ((congrArg (fun g => K.map g k)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
            (K.map_id_apply _ k))
      · refine SSet.stdSimplex.ext _ _ fun j => ?_
        rw [Subsingleton.elim (α := Fin 1) j 0]
        exact hs
    exact hP (SSet.Edge.mk (ψ.app _ (K.σ 0 k, c)) (key 1 r rfl) (key 0 r' rfl))
      (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) rfl (hedge k c))
  obtain ⟨r₀, hr₀⟩ := exists_ne i
  let y₀ : (Λ[N + 1, i] : SSet.{u}) _⦋0⦌ :=
    (Λ[N + 1, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋N⦌ 0).op
      (SSet.horn.face i r₀ hr₀)
  have hψ : ∀ (k : K _⦋0⦌) (t : (Δ[N + 1] : SSet.{u}) _⦋0⦌), P (ψ.app _ (k, t)) := fun k t => by
    obtain ⟨r, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    obtain ⟨r₁, hr₁⟩ : ∃ r₁, SSet.stdSimplex.obj₀Equiv.symm r₁ = y₀.1 :=
      SSet.stdSimplex.obj₀Equiv.symm.surjective _
    have e₁ : P (ψ.app _ (k, SSet.stdSimplex.obj₀Equiv.symm r₁)) := by
      have e : uncurry (a ≫ (SSet.core _).ι) ≫ T.ι = K ◁ Λ[N + 1, i].ι ≫ ψ := by
        rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_left]
        exact congrArg uncurry (sq.w =≫ (SSet.core _).ι)
      have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌))
        ((k, y₀) : (K ⊗ (Λ[N + 1, i] : SSet.{u})) _⦋0⦌)
      refine (congrArg P (e'.trans ?_)).mp
        (SSet.prop_of_mem_fullSubcomplex ((uncurry (a ≫ (SSet.core _).ι)).app _ (k, y₀)).2)
      exact congrArg (ψ.app _) (Prod.ext rfl hr₁.symm)
    rcases le_total r r₁ with h | h
    exacts [(hle k r r₁ h).2 e₁, (hle k r₁ r h).1 e₁]
  let ψ' : K ⊗ Δ[N + 1] ⟶ (T : SSet.{u}) := SSet.Subcomplex.lift ψ (by
    rintro m _ ⟨x, rfl⟩ s
    exact (congrArg P (NatTrans.naturality_apply ψ _ x)).mp (hψ _ _))
  have hc : SSet.Subcomplex.range (curry ψ') ≤ SSet.core ((ihom K).obj (T : SSet.{u})) :=
    SSet.range_le_core_ihom _ fun k c => SSet.isEquivalenceEdge_fullSubcomplex _
      (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) rfl (hedge k c))
  have hψ' : curry ψ' ≫ (ihom K).map T.ι = b ≫ (SSet.core _).ι := by
    exact (MonoidalClosed.curry_natural_right ψ' T.ι).symm.trans
      ((congrArg curry (SSet.Subcomplex.lift_ι _ _)).trans (MonoidalClosed.curry_uncurry _))
  refine CommSq.HasLift.mk' ⟨SSet.Subcomplex.lift _ hc, ?_, ?_⟩
  · refine (cancel_mono ((SSet.core _).ι ≫ (ihom K).map T.ι)).1 ?_
    exact (congrArg (Λ[N + 1, i].ι ≫ ·) hψ').trans (sq.w =≫ (SSet.core _).ι).symm
  · exact (cancel_mono (SSet.core _).ι).1 hψ'

/-- The component in the core of a vertex. -/
abbrev coreClass (x : X _⦋0⦌) : SSet.π₀ (SSet.core X : SSet.{u}) :=
  SSet.π₀.mk ⟨x, Canon.vertex_mem_core x⟩

/-- The vertices equivalent to one of a part: those in a component of the core which meets it. -/
abbrev fullPartClosure (P : X _⦋0⦌ → Prop) : X _⦋0⦌ → Prop := fun x =>
  ∃ a, P a ∧ coreClass a = coreClass x

/-- A part lies in its closure under equivalence. -/
theorem le_fullPartClosure (P : X _⦋0⦌ → Prop) (a : X _⦋0⦌) (ha : P a) :
    fullPartClosure P ((𝟙 X : X ⟶ X).app _ a) :=
  ⟨a, ha, rfl⟩

/-- The inclusion of a full part into that of its closure is a weak equivalence of cores of
maps. -/
theorem isWeakEquivalence_coreMap_fullPart_closure (P : X _⦋0⦌ → Prop) (K : SSet.{u}) :
    IsWeakEquivalence
      (SSet.coreMap ((ihom K).map (SSet.fullPartMap (𝟙 X) (le_fullPartClosure P)))) := by
  have := SSet.quasicategory_fullSubcomplex (X := X) P
  have := SSet.quasicategory_fullSubcomplex (X := X) (fullPartClosure P)
  have hcat := SSet.isCategoricalEquivalence_fullPartMap
    (SSet.isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ (𝟙 X)))
    (le_fullPartClosure P) fun x ⟨a, ha, h⟩ => by
      obtain ⟨e⟩ := Canon.nonempty_edge_of_π₀_mk_eq (X := (SSet.core X : SSet.{u})) h
      refine ⟨a, e.map (SSet.core X).ι, ha, ?_⟩
      have he := e.edge.2 (𝟙 _)
      rw [op_id, X.map_id_apply] at he
      exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' e.edge.1) rfl he
  exact (isWeakEquivalence_iff _).1 (SSet.isWeakEquivalence_coreMap (K := K) hcat)

/-- The inclusion of a full part is a homotopy monomorphism of cores of maps. -/
theorem isHomotopyPullback_diag_core_fullSubcomplex_ι (P : X _⦋0⦌ → Prop) (K : SSet.{u}) :
    IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom K).map (X.fullSubcomplex_o P).ι))
      (SSet.coreMap ((ihom K).map (X.fullSubcomplex_o P).ι)) := by
  let Q := fullPartClosure P
  have hQ : ∀ {x y : X _⦋0⦌} (e : SSet.Edge x y), SSet.IsEquivalenceEdge_o e → (Q x ↔ Q y) :=
    fun {x y} e he => by
      have h : coreClass x = coreClass y :=
        SSet.π₀.sound (X := (SSet.core X : SSet.{u}))
          (SSet.Edge.mk ⟨e.edge, SSet.edge_mem_core
              (SSet.isEquivalenceEdge_of_edge_eq (e := e) rfl he)⟩
            (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))
      simp only [Q, fullPartClosure, h]
  have := SSet.quasicategory_fullSubcomplex (X := X) P
  have := SSet.quasicategory_fullSubcomplex (X := X) Q
  have hwe := isWeakEquivalence_coreMap_fullPart_closure P K
  have := fibration_coreMap_fullSubcomplex_ι Q hQ K
  have : Mono (SSet.coreMap ((ihom K).map (X.fullSubcomplex_o Q).ι)) :=
    ⟨fun u v h => (cancel_mono ((SSet.core _).ι ≫ (ihom K).map (X.fullSubcomplex_o Q).ι)).1
      ((Category.assoc _ _ _).symm.trans ((h =≫ (SSet.core _).ι).trans (Category.assoc _ _ _)))⟩
  have e : SSet.coreMap ((ihom K).map (X.fullSubcomplex_o P).ι) =
      SSet.coreMap ((ihom K).map (SSet.fullPartMap (𝟙 X) (le_fullPartClosure P))) ≫
        SSet.coreMap ((ihom K).map (X.fullSubcomplex_o Q).ι) := by
    rw [← SSet.coreMap_comp, ← (ihom K).map_comp]
    rfl
  rw [e]
  exact isHomotopyPullback_diag_comp (isHomotopyPullback_diag_of_isWeakEquivalence hwe)
    (isHomotopyPullback_diag_of_mono _)

end HigherCat.Bridge
