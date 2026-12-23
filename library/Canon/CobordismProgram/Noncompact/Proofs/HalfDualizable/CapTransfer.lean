import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Bridge.Proofs.HigherCat.HoEquivalence.Replacement
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.CapPredicate

/-!
# Caps along levelwise weak equivalences

A levelwise weak equivalence of targets gives equivalences of the homotopy categories of the
truncations and reflects adjunction cells, so an object has a cap exactly when its image has one.

## Main results

* `CobordismProgram.Noncompact.adjHom_map_iff`
* `CobordismProgram.Noncompact.exists_cap_map_iff`: caps along equivalences, for any relation.
* `CobordismProgram.Noncompact.hasCap_map_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionOne (IsUniversalArrow)
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismProgram.Noncompact

section Equivalence

variable {E D E' D' : Type*} [Category E] [Category D] [Category E'] [Category D']
  {P μ : E ⥤ D} {P' μ' : E' ⥤ D'} {K₂ : E ⥤ E'} {K₁ : D ⥤ D'}

/-- Unique lifts over a first part are reflected by fully faithful functors. -/
theorem existsUnique_lift_of_map [K₂.Full] [K₂.Faithful] [K₁.Faithful] (σ : P ⋙ K₁ ≅ K₂ ⋙ P')
    (τ : μ ⋙ K₁ ≅ K₂ ⋙ μ') {T : E} {U : D} (f : μ.obj T ⟶ U)
    (h : ∀ (S : E') (j : P'.obj S ≅ P'.obj (K₂.obj T)) (g : μ'.obj S ⟶ K₁.obj U),
      ∃! Φ : S ⟶ K₂.obj T, P'.map Φ = j.hom ∧ μ'.map Φ ≫ τ.inv.app T ≫ K₁.map f = g)
    (S : E) (j : P.obj S ≅ P.obj T) (g : μ.obj S ⟶ U) :
    ∃! Φ : S ⟶ T, P.map Φ = j.hom ∧ μ.map Φ ≫ f = g := by
  have nσ : ∀ Φ : S ⟶ T,
      P'.map (K₂.map Φ) = σ.inv.app S ≫ K₁.map (P.map Φ) ≫ σ.hom.app T := fun Φ ↦ by
    rw [← cancel_epi (σ.hom.app S), Iso.hom_inv_id_app_assoc]
    exact (σ.hom.naturality Φ).symm
  have nτ : ∀ Φ : S ⟶ T, μ'.map (K₂.map Φ) ≫ τ.inv.app T ≫ K₁.map f =
      τ.inv.app S ≫ K₁.map (μ.map Φ ≫ f) := fun Φ ↦ by
    rw [Functor.map_comp]
    exact τ.inv.naturality_assoc Φ (K₁.map f)
  obtain ⟨Φ', ⟨h₁, h₂⟩, hu⟩ := h (K₂.obj S) ((σ.app S).symm ≪≫ K₁.mapIso j ≪≫ σ.app T)
    (τ.inv.app S ≫ K₁.map g)
  obtain ⟨Φ, rfl⟩ := K₂.map_surjective Φ'
  refine ⟨Φ, ⟨K₁.map_injective ?_, K₁.map_injective ?_⟩, fun Ψ ⟨hΨ₁, hΨ₂⟩ ↦
    K₂.map_injective (hu _ ⟨?_, ?_⟩)⟩
  · rw [← cancel_mono (σ.hom.app T)]
    simpa [nσ] using h₁
  · simpa [nτ] using h₂
  · simp [nσ, hΨ₁]
  · rw [nτ, hΨ₂]

/-- Unique lifts over a first part pass along equivalences. -/
theorem existsUnique_lift_map [K₂.IsEquivalence] [K₁.IsEquivalence] (σ : P ⋙ K₁ ≅ K₂ ⋙ P')
    (τ : μ ⋙ K₁ ≅ K₂ ⋙ μ') {T : E} {U : D} (f : μ.obj T ⟶ U) :
    (∀ (S : E) (j : P.obj S ≅ P.obj T) (g : μ.obj S ⟶ U),
        ∃! Φ : S ⟶ T, P.map Φ = j.hom ∧ μ.map Φ ≫ f = g) ↔
      ∀ (S : E') (j : P'.obj S ≅ P'.obj (K₂.obj T)) (g : μ'.obj S ⟶ K₁.obj U),
        ∃! Φ : S ⟶ K₂.obj T, P'.map Φ = j.hom ∧
          μ'.map Φ ≫ τ.inv.app T ≫ K₁.map f = g := by
  have nσ : ∀ {S : E} (Φ : S ⟶ T),
      P'.map (K₂.map Φ) = σ.inv.app S ≫ K₁.map (P.map Φ) ≫ σ.hom.app T := fun {S} Φ ↦ by
    rw [← cancel_epi (σ.hom.app S), Iso.hom_inv_id_app_assoc]
    exact (σ.hom.naturality Φ).symm
  have nτ : ∀ {S : E} (Φ : S ⟶ T),
      μ'.map (K₂.map Φ) ≫ τ.inv.app T ≫ K₁.map f = τ.inv.app S ≫ K₁.map (μ.map Φ ≫ f) :=
    fun {S} Φ ↦ by
    rw [Functor.map_comp]
    exact τ.inv.naturality_assoc Φ (K₁.map f)
  refine ⟨fun h S' j' g' ↦ ?_, fun h S j g ↦ ?_⟩
  · obtain ⟨S, ⟨s⟩⟩ := Functor.EssSurj.mem_essImage (F := K₂) S'
    obtain ⟨j₀, hj₀⟩ := (Functor.FullyFaithful.ofFullyFaithful K₁).isoEquiv.surjective
      (σ.app S ≪≫ P'.mapIso s ≪≫ j' ≪≫ (σ.app T).symm)
    obtain ⟨g₀, hg₀⟩ := K₁.map_surjective (τ.hom.app S ≫ μ'.map s.hom ≫ g')
    have hj : K₁.map j₀.hom = σ.hom.app S ≫ P'.map s.hom ≫ j'.hom ≫ σ.inv.app T :=
      (congrArg Iso.hom hj₀).trans (by simp)
    obtain ⟨Φ, ⟨h₁, h₂⟩, hu⟩ := h S j₀ g₀
    refine ⟨s.inv ≫ K₂.map Φ, ⟨?_, ?_⟩, fun Ψ ⟨hΨ₁, hΨ₂⟩ ↦ ?_⟩
    · rw [Functor.map_comp, nσ, h₁, hj]
      simp [← Functor.map_comp_assoc]
    · rw [Functor.map_comp, Category.assoc, nτ, h₂, hg₀]
      simp [← Functor.map_comp_assoc]
    · obtain ⟨Ψ₀, hΨ₀⟩ := K₂.map_surjective (s.hom ≫ Ψ)
      have e : Ψ₀ = Φ := hu Ψ₀ ⟨K₁.map_injective ?_, K₁.map_injective ?_⟩
      · rw [← e, hΨ₀, Iso.inv_hom_id_assoc]
      · rw [hj, ← cancel_epi (σ.inv.app S), ← cancel_mono (σ.hom.app T)]
        simp only [Category.assoc]
        rw [← nσ, hΨ₀, Functor.map_comp, hΨ₁]
        simp
      · rw [hg₀, ← cancel_epi (τ.inv.app S), ← nτ, hΨ₀, Functor.map_comp, Category.assoc, hΨ₂]
        simp
  · exact existsUnique_lift_of_map σ τ f h S j g

/-- Unique bendings fixing the second part pass along fully faithful functors. -/
theorem existsUnique_bend_map [K₂.Full] [K₂.Faithful] [K₁.Full] [K₁.Faithful]
    (σ : P ⋙ K₁ ≅ K₂ ⋙ P') (τ : μ ⋙ K₁ ≅ K₂ ⋙ μ') {T : E} {U : D} (c : U ⟶ μ.obj T) :
    (∀ g : U ⟶ μ.obj T, ∃! Φ : T ⟶ T, P.map Φ = 𝟙 _ ∧ c ≫ μ.map Φ = g) ↔
      ∀ g : K₁.obj U ⟶ μ'.obj (K₂.obj T), ∃! Φ : K₂.obj T ⟶ K₂.obj T,
        P'.map Φ = 𝟙 _ ∧ (K₁.map c ≫ τ.hom.app T) ≫ μ'.map Φ = g := by
  have n₁ : ∀ Φ : T ⟶ T, P'.map (K₂.map Φ) = 𝟙 _ ↔ P.map Φ = 𝟙 _ := fun Φ ↦ by
    have e : P'.map (K₂.map Φ) = σ.inv.app T ≫ K₁.map (P.map Φ) ≫ σ.hom.app T := by
      rw [← cancel_epi (σ.hom.app T), Iso.hom_inv_id_app_assoc]
      exact (σ.hom.naturality Φ).symm
    refine ⟨fun h ↦ K₁.map_injective ?_, fun h ↦ by simp [e, h]⟩
    rw [e] at h
    rw [← cancel_epi (σ.inv.app T), ← cancel_mono (σ.hom.app T)]
    simpa using h
  have n₂ : ∀ Φ : T ⟶ T, (K₁.map c ≫ τ.hom.app T) ≫ μ'.map (K₂.map Φ) =
      K₁.map (c ≫ μ.map Φ) ≫ τ.hom.app T := fun Φ ↦ by
    rw [Category.assoc, Functor.map_comp, Category.assoc]
    exact congrArg (K₁.map c ≫ ·) (τ.hom.naturality Φ).symm
  refine ⟨fun h g' ↦ ?_, fun h g ↦ ?_⟩
  · obtain ⟨g, hg⟩ := K₁.map_surjective (g' ≫ τ.inv.app T)
    obtain ⟨Φ, ⟨h₁, h₂⟩, hu⟩ := h g
    refine ⟨K₂.map Φ, ⟨(n₁ Φ).2 h₁, by rw [n₂, h₂, hg]; simp⟩, fun Ψ ⟨hΨ₁, hΨ₂⟩ ↦ ?_⟩
    obtain ⟨Ψ₀, rfl⟩ := K₂.map_surjective Ψ
    rw [hu Ψ₀ ⟨(n₁ Ψ₀).1 hΨ₁, K₁.map_injective ?_⟩]
    rw [hg, ← hΨ₂, n₂]
    simp
  · obtain ⟨Φ', ⟨h₁, h₂⟩, hu⟩ := h (K₁.map g ≫ τ.hom.app T)
    obtain ⟨Φ, rfl⟩ := K₂.map_surjective Φ'
    rw [n₂, cancel_mono] at h₂
    exact ⟨Φ, ⟨(n₁ Φ).1 h₁, K₁.map_injective h₂⟩, fun Ψ ⟨hΨ₁, hΨ₂⟩ ↦
      K₂.map_injective (hu _ ⟨(n₁ Ψ).2 hΨ₁, by rw [n₂, hΨ₂]⟩)⟩

end Equivalence

/-- **Caps along equivalences.**  For a map of diagrams on `Γ` which gives equivalences of
homotopy categories over no, one and two labels, universal and bending arrows with related images
are found over an object exactly when related ones are found over its image, for relations which
are invariant under isomorphisms of the ends. -/
theorem exists_cap_map_iff {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} (Z : A ⟶ A')
    [(hoCat.map (Z.app (0 : ℕ))).IsEquivalence] [(hoCat.map (Z.app (1 : ℕ))).IsEquivalence]
    [(hoCat.map (Z.app (2 : ℕ))).IsEquivalence]
    (R : ∀ {a b : hoCat (A.obj (1 : ℕ))}, (a ⟶ b) → (b ⟶ a) → Prop)
    (R' : ∀ {a b : hoCat (A'.obj (1 : ℕ))}, (a ⟶ b) → (b ⟶ a) → Prop)
    (hR : ∀ {a b : hoCat (A.obj (1 : ℕ))} (f : a ⟶ b) (g : b ⟶ a),
      R' ((hoCat.map (Z.app (1 : ℕ))).map f) ((hoCat.map (Z.app (1 : ℕ))).map g) ↔ R f g)
    (hR' : ∀ {a b a' b' : hoCat (A'.obj (1 : ℕ))} (i : a' ≅ a) (j : b ≅ b') {f : a ⟶ b}
      {g : b ⟶ a}, R' f g → R' (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv))
    (x : hoCat (A.obj (1 : ℕ))) :
    (∃ (T : hoCat (A'.obj (2 : ℕ))) (U : hoCat (A'.obj (1 : ℕ)))
      (c : U ⟶ (foldFunctor A').obj T) (e : (foldFunctor A').obj T ⟶ U),
      Nonempty ((partFunctor A' 0).obj T ≅ (hoCat.map (Z.app (1 : ℕ))).obj x) ∧
        (∃ u : hoCat (A'.obj (0 : ℕ)),
          Nonempty (U ≅ (hoCat.map (A'.map (SegalGamma.ofFun (m' := 1) ![]))).obj u)) ∧
        IsUniversalArrow A' e ∧ IsBendingArrow A' c ∧ R' c e) ↔
    ∃ (T : hoCat (A.obj (2 : ℕ))) (U : hoCat (A.obj (1 : ℕ)))
      (c : U ⟶ (foldFunctor A).obj T) (e : (foldFunctor A).obj T ⟶ U),
      Nonempty ((partFunctor A 0).obj T ≅ x) ∧
        (∃ u : hoCat (A.obj (0 : ℕ)),
          Nonempty (U ≅ (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![]))).obj u)) ∧
        IsUniversalArrow A e ∧ IsBendingArrow A c ∧ R c e := by
  let K₀ := hoCat.map (Z.app (0 : ℕ))
  let K₁ := hoCat.map (Z.app (1 : ℕ))
  let K₂ := hoCat.map (Z.app (2 : ℕ))
  let σ : ∀ i : Fin 2, partFunctor A i ⋙ K₁ ≅ K₂ ⋙ partFunctor A' i :=
    fun i ↦ eqToIso (hoCat_map_comp_app Z _)
  let τ : foldFunctor A ⋙ K₁ ≅ K₂ ⋙ foldFunctor A' := eqToIso (hoCat_map_comp_app Z _)
  let υ : hoCat.map (A.map (SegalGamma.ofFun (m := 0) (m' := 1) ![])) ⋙ K₁ ≅
      K₀ ⋙ hoCat.map (A'.map (SegalGamma.ofFun (m := 0) (m' := 1) ![])) :=
    eqToIso (hoCat_map_comp_app Z _)
  have key : ∀ {T : hoCat (A.obj (2 : ℕ))} {U : hoCat (A.obj (1 : ℕ))}
      (c : U ⟶ (foldFunctor A).obj T) (e : (foldFunctor A).obj T ⟶ U),
      (IsUniversalArrow A' (τ.inv.app T ≫ K₁.map e) ∧
        IsBendingArrow A' (K₁.map c ≫ τ.hom.app T) ∧
        R' (K₁.map c ≫ τ.hom.app T) (τ.inv.app T ≫ K₁.map e)) ↔
      (IsUniversalArrow A e ∧ IsBendingArrow A c ∧ R c e) := by
    intro T U c e
    refine and_congr (existsUnique_lift_map (σ 0) τ e).symm (and_congr
      (existsUnique_bend_map (σ 1) τ c).symm ?_)
    refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ (hR c e)
    · simpa [K₁] using hR' (Iso.refl _) (τ.app T).symm h
    · simpa [K₁] using hR' (Iso.refl _) (τ.app T) h
  refine ⟨?_, ?_⟩
  · rintro ⟨T', U', c', e', ⟨j⟩, ⟨u', ⟨i⟩⟩, h⟩
    obtain ⟨T, ⟨t⟩⟩ := Functor.EssSurj.mem_essImage (F := K₂) T'
    obtain ⟨u, ⟨v⟩⟩ := Functor.EssSurj.mem_essImage (F := K₀) u'
    let U : hoCat (A.obj (1 : ℕ)) :=
      (hoCat.map (A.map (SegalGamma.ofFun (m := 0) (m' := 1) ![]))).obj u
    let a : K₁.obj U ≅ U' := υ.app u ≪≫
      (hoCat.map (A'.map (SegalGamma.ofFun (m := 0) (m' := 1) ![]))).mapIso v ≪≫ i.symm
    let b : K₁.obj ((foldFunctor A).obj T) ≅ (foldFunctor A').obj T' :=
      τ.app T ≪≫ (foldFunctor A').mapIso t
    obtain ⟨c, hc⟩ := K₁.map_surjective (a.hom ≫ c' ≫ b.inv)
    obtain ⟨e, he⟩ := K₁.map_surjective (b.hom ≫ e' ≫ a.inv)
    obtain ⟨j₀, -⟩ := (Functor.FullyFaithful.ofFullyFaithful K₁).isoEquiv.surjective
      ((σ 0).app T ≪≫ (partFunctor A' 0).mapIso t ≪≫ j)
    refine ⟨T, U, c, e, ⟨j₀⟩, ⟨u, ⟨Iso.refl _⟩⟩, (key c e).1 ⟨?_, ?_, ?_⟩⟩
    · exact h.1.of_iso t a.symm (by rw [he]; simp [b])
    · exact h.2.1.of_iso t.symm a (by rw [hc]; simp [b])
    · have h' := hR' a ((foldFunctor A').mapIso t).symm h.2.2
      rw [hc, he]
      simpa [b] using h'
  · rintro ⟨T, U, c, e, ⟨j⟩, ⟨u, ⟨i⟩⟩, h⟩
    exact ⟨K₂.obj T, K₁.obj U, K₁.map c ≫ τ.hom.app T, τ.inv.app T ≫ K₁.map e,
      ⟨(σ 0).symm.app T ≪≫ K₁.mapIso j⟩, ⟨K₀.obj u, ⟨K₁.mapIso i ≪≫ υ.app u⟩⟩, (key c e).2 h⟩

variable {X Y : NUpleSimplicialSpace.{0} 2}

/-- A levelwise weak equivalence reflects left adjoint edges. -/
theorem IsLeftAdjointEdge.of_map {Z Z' : SimplicialObject (SimplicialObject SSet.{0})}
    (φ : Z ⟶ Z') (hZ : ∀ a b, SSet.KanComplex ((Z.obj a).obj b))
    (hZ' : ∀ a b, SSet.KanComplex ((Z'.obj a).obj b))
    (hφ : ∀ a b, IsWeakEquivalence ((φ.app a).app b)) {f : levelPoint Z 1}
    (h : IsLeftAdjointEdge Z' (mapPoint φ f)) : IsLeftAdjointEdge Z f := by
  obtain ⟨ω', hω', he⟩ := h
  obtain ⟨c, hc⟩ := (hφ (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk ω')
  obtain ⟨ω, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨ω, AdmitsAdjoints.IsAdjunctionCell.of_map φ hZ hZ' hφ
    (isAdjunctionCell_of_π₀_eq hZ' hc.symm hω'), (hφ (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.1 ?_⟩
  rw [← π₀_mk_edgeOf_map, SSet.mapπ₀_mk, ← he]
  exact π₀_mk_app_eq _ hc

/-- Along a levelwise weak equivalence adjoint morphisms are reflected. -/
theorem adjHom_map_iff (φ : X ⟶ Y) (HX : HasCompleteCells X) (HY : HasCompleteCells Y)
    (hX : ∀ k, SSet.KanComplex (X.obj k)) (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (hφ : ∀ k, IsWeakEquivalence (φ.app k)) [(hoCat.map ((truncation 1 1).map φ)).Faithful]
    {A B : hoCat ((truncation 1 1).obj X)} {f : A ⟶ B} {g : B ⟶ A} :
    AdjHom HY ((hoCat.map ((truncation 1 1).map φ)).map f)
        ((hoCat.map ((truncation 1 1).map φ)).map g) ↔ AdjHom HX f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map φ HY⟩
  obtain ⟨F, hF⟩ := exists_reads HX f (a := ⟨cellPoint A.as⟩) (b := ⟨cellPoint B.as⟩) rfl rfl
  have h₁ := (exists_adjHom_iff (hF.map φ HY)).1 ⟨_, h⟩
  have e : mapPoint (pinnedι (Y.cells 1)) ((cellsMarkMap φ HX HY).arr F).edge =
      mapPoint (cellsMap 1 φ) (mapPoint (pinnedι (X.cells 1)) F.edge) :=
    congrArg (fun t ↦ ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) F.edge)
      (pinnedMap_comp_pinnedι (cellsMap 1 φ))
  rw [e] at h₁
  obtain ⟨g', hg'⟩ := (exists_adjHom_iff hF).2 (IsLeftAdjointEdge.of_map (cellsMap 1 φ)
    (fun _ _ ↦ hX _) (fun _ _ ↦ hY _) (fun _ _ ↦ hφ _) h₁)
  rwa [(hoCat.map ((truncation 1 1).map φ)).map_injective (h.right_unique (hg'.map φ HY))]

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The functors of homotopy categories of a map of targets commute with those of labels. -/
def hoCatSquare (F : C ⟶ C') {m m' : SegalGamma} (g : m ⟶ m') :
    hoCat.map ((C ⋙ truncation 1 1).map g) ⋙ hoCat.map ((truncation 1 1).map (F.app m')) ≅
      hoCat.map ((truncation 1 1).map (F.app m)) ⋙ hoCat.map ((C' ⋙ truncation 1 1).map g) :=
  eqToIso (by
    rw [← hoCat.map_comp, ← hoCat.map_comp]
    exact congrArg hoCat.map ((Functor.whiskerRight F (truncation 1 1)).naturality g))

/-- A levelwise weak equivalence of targets gives equivalences of homotopy categories. -/
theorem isEquivalence_hoCat_map_truncation (hC : IsSymmetricMonoidalComplete C)
    (hC' : IsSymmetricMonoidalComplete C') (F : C ⟶ C')
    (hF : ∀ m k, IsWeakEquivalence ((F.app m).app k)) (m : SegalGamma) :
    (hoCat.map ((truncation 1 1).map (F.app m))).IsEquivalence :=
  HoCatSanity.hoCat.map_isEquivalence_of_isDwyerKanEquivalence
    (hasCompleteCells hC m).segalTrunc (hasCompleteCells hC' m).segalTrunc _
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence ((truncation 1 1).map (F.app m))
      (fun _ ↦ (hC.2 m).2.1 _) (fun _ ↦ (hC'.2 m).2.1 _) fun _ ↦ hF m _)

/-- **Caps along a levelwise weak equivalence.** -/
theorem hasCap_map_iff (hC : IsSymmetricMonoidalComplete C) (hC' : IsSymmetricMonoidalComplete C')
    (F : C ⟶ C') (hF : ∀ m k, IsWeakEquivalence ((F.app m).app k))
    (x : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) :
    HasCap hC' ((hoCat.map ((truncation 1 1).map (F.app (1 : ℕ)))).obj x) ↔ HasCap hC x := by
  let Z := Functor.whiskerRight F (truncation 1 1)
  have : (hoCat.map (Z.app (0 : ℕ))).IsEquivalence :=
    isEquivalence_hoCat_map_truncation hC hC' F hF _
  have : (hoCat.map (Z.app (1 : ℕ))).IsEquivalence :=
    isEquivalence_hoCat_map_truncation hC hC' F hF _
  have : (hoCat.map (Z.app (2 : ℕ))).IsEquivalence :=
    isEquivalence_hoCat_map_truncation hC hC' F hF _
  have : (hoCat.map ((truncation 1 1).map (F.app (1 : ℕ)))).Faithful :=
    inferInstanceAs (hoCat.map (Z.app (1 : ℕ))).Faithful
  exact exists_cap_map_iff Z (AdjHom (hasCompleteCells hC (1 : ℕ)))
    (AdjHom (hasCompleteCells hC' (1 : ℕ)))
    (fun _ _ ↦ adjHom_map_iff (F.app (1 : ℕ)) _ _ (fun _ ↦ (hC.2 _).2.1 _)
      (fun _ ↦ (hC'.2 _).2.1 _) (hF _))
    (fun i j _ _ h ↦ by simpa using ((adjHom_inv _ i.hom).comp h).comp (adjHom_inv _ j.hom)) x

end CobordismProgram.Noncompact
