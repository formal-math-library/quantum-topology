import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.ToInvSpace

/-!
# Fully faithful and essentially surjective maps of complete Segal spaces

A map of complete Segal spaces that induces weak homotopy equivalences of all spaces of arrows
and meets every path component of objects is a weak homotopy equivalence on the space of
objects. Full faithfulness identifies the invertible arrows of the source with the base change
of those of the target; completeness turns this into the statement that the map of spaces of
objects has a diagonal that is a weak homotopy equivalence, and such a map is a weak homotopy
equivalence once it meets every component.

A map of Segal spaces that is a weak homotopy equivalence at the levels `0` and `1` is one at
every level.

## Main statements

* `HigherCat.isWeakEquivalence_of_isWeakEquivalence_diagonal`
* `HigherCat.isWeakEquivalence_app_zero_of_isCompleteSegalSpace`
* `HigherCat.isWeakEquivalence_app_of_isSegalSpace`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

variable {A B : SSet.{u}}

/-- If a map over a weak homotopy equivalence of bases induces weak homotopy equivalences of
homotopy fibres over one point of each path component, it is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_hoFibres {X X' : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex X']
    [SSet.KanComplex A] [SSet.KanComplex B] {e : X ⟶ A} {e' : X' ⟶ B} {α : X ⟶ X'} {g : A ⟶ B}
    (hg : IsWeakEquivalence g) (w : e ≫ g = α ≫ e')
    (h : ∀ c : A _⦋0⦌, ∃ c₀ : A _⦋0⦌, SSet.π₀.mk c = SSet.π₀.mk c₀ ∧
      ∃ (b : Δ[0] ⟶ A) (b' : Δ[0] ⟶ B) (hb : b ≫ g = 𝟙 _ ≫ b'), b = SSet.const c₀ ∧
        IsWeakEquivalence (hoPullback.map α (𝟙 Δ[0]) g w hb)) :
    IsWeakEquivalence α := by
  have hV := isWeakEquivalence_hoPullback_map_of_fibres w h
  have hW : IsWeakEquivalence (hoPullback.map (f := e') (g := g) (f' := e') (g' := 𝟙 B) (𝟙 X') g
      (𝟙 B) (by simp) (by simp)) :=
    isWeakEquivalence_hoPullback_map (isWeakEquivalence_id X') hg _ _
  have eq : hoPullback.lift (a := 𝟙 X) (b := e) (f := e) (g := 𝟙 A) (by simp) ≫
      hoPullback.map (f := e) (g := 𝟙 A) (f' := e') (g' := g) α (𝟙 A) g w rfl ≫
        hoPullback.map (f := e') (g := g) (f' := e') (g' := 𝟙 B) (𝟙 X') g (𝟙 B) (by simp)
          (by simp) =
      α ≫ hoPullback.lift (a := 𝟙 X') (b := e') (f := e') (g := 𝟙 B) (by simp) := by
    rw [← Category.assoc, hoPullback.lift_map, hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (by simp) (by simp [w])
  exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_lift_id e')
    (eq ▸ (isWeakEquivalence_hoPullback_lift_id e).comp (hV.comp hW))

/-- A map of Kan complexes that meets every path component and whose diagonal is a weak homotopy
equivalence, in the form that the source maps by a weak homotopy equivalence to the homotopy
fibre product of the diagonal of the target and the square of the map, is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_of_isWeakEquivalence_diagonal [SSet.KanComplex A] [SSet.KanComplex B]
    (φ : A ⟶ B) (hs : Function.Surjective (SSet.mapπ₀ φ))
    (w : φ ≫ lift (𝟙 B) (𝟙 B) = lift (𝟙 A) (𝟙 A) ≫ (φ ⊗ₘ φ))
    (hd : IsWeakEquivalence (hoPullback.lift w)) : IsWeakEquivalence φ := by
  have := fibration_hoPullback_snd φ (𝟙 B)
  have := kanComplex_hoPullback φ (𝟙 B)
  have hj := isWeakEquivalence_hoPullback_lift_id φ
  generalize hjdef : hoPullback.lift (a := 𝟙 A) (b := φ) (f := φ) (g := 𝟙 B) (by simp) = j at hj
  have hjp : j ≫ hoPullback.snd φ (𝟙 B) = φ := by rw [← hjdef, hoPullback.lift_snd]
  generalize hpdef : hoPullback.snd φ (𝟙 B) = p at hjp
  have : Fibration p := hpdef ▸ inferInstance
  have := kanComplex_tensor A A
  have := kanComplex_tensor B B
  have := kanComplex_tensor (hoPullback φ (𝟙 B)) (hoPullback φ (𝟙 B))
  have := fibration_tensorHom p p
  -- the diagonal of the fibration is a weak homotopy equivalence
  let χ : pullback p p ⟶ pullback (p ⊗ₘ p) (lift (𝟙 B) (𝟙 B)) :=
    pullback.lift (lift (pullback.fst p p) (pullback.snd p p)) (pullback.fst p p ≫ p) (by
      ext : 1 <;> simp [pullback.condition])
  have hc₁ : pullback.fst (p ⊗ₘ p) (lift (𝟙 B) (𝟙 B)) ≫ fst _ _ ≫ p =
      pullback.snd (p ⊗ₘ p) (lift (𝟙 B) (𝟙 B)) := by
    simpa using congrArg (· ≫ fst B B) (pullback.condition (f := p ⊗ₘ p) (g := lift (𝟙 B) (𝟙 B)))
  have hc₂ : pullback.fst (p ⊗ₘ p) (lift (𝟙 B) (𝟙 B)) ≫ snd _ _ ≫ p =
      pullback.snd (p ⊗ₘ p) (lift (𝟙 B) (𝟙 B)) := by
    simpa using congrArg (· ≫ snd B B) (pullback.condition (f := p ⊗ₘ p) (g := lift (𝟙 B) (𝟙 B)))
  have : IsIso χ := by
    refine ⟨pullback.lift (pullback.fst _ _ ≫ fst _ _) (pullback.fst _ _ ≫ snd _ _)
      (by rw [Category.assoc, Category.assoc, hc₁, hc₂]), ?_, ?_⟩
    · apply pullback.hom_ext <;> simp [χ]
    · apply pullback.hom_ext
      · ext : 1 <;> simp [χ]
      · simp [χ, hc₁]
  let δ : A ⟶ pullback p p := pullback.lift j j rfl
  have hδ : IsWeakEquivalence δ := by
    have hμ := isWeakEquivalence_hoPullback_lift_of_isPullback
      (IsPullback.of_hasPullback (p ⊗ₘ p) (lift (𝟙 B) (𝟙 B)))
    have hjj : IsWeakEquivalence (j ⊗ₘ j) := isWeakEquivalence_tensorHom hj hj
    have hm : IsWeakEquivalence (hoPullback.map (f := lift (𝟙 B) (𝟙 B)) (g := φ ⊗ₘ φ)
        (f' := lift (𝟙 B) (𝟙 B)) (g' := p ⊗ₘ p) (𝟙 B) (j ⊗ₘ j) (𝟙 (B ⊗ B)) (by simp)
        (by rw [Category.comp_id, tensorHom_comp_tensorHom, hjp])) :=
      isWeakEquivalence_hoPullback_map (isWeakEquivalence_id B) hjj _ _
    refine IsWeakEquivalence.of_comp_right ((isWeakEquivalence_of_isIso χ).comp hμ) ?_
    have e : δ ≫ χ ≫ hoPullback.lift
        (IsPullback.of_hasPullback (p ⊗ₘ p) (lift (𝟙 B) (𝟙 B))).w.symm =
        hoPullback.lift w ≫ hoPullback.map (f := lift (𝟙 B) (𝟙 B)) (g := φ ⊗ₘ φ)
          (f' := lift (𝟙 B) (𝟙 B)) (g' := p ⊗ₘ p) (𝟙 B) (j ⊗ₘ j) (𝟙 (B ⊗ B)) (by simp)
          (by rw [Category.comp_id, tensorHom_comp_tensorHom, hjp]) := by
      rw [hoPullback.comp_lift, hoPullback.comp_lift, hoPullback.lift_map]
      refine hoPullback.lift_congr _ ?_ ?_
      · simp [δ, χ, hjp]
      · ext : 1 <;> simp [δ, χ]
    exact e ▸ hd.comp hm
  have : Fibration (pullback.snd p p) := fibration_of_isPullback (IsPullback.of_hasPullback p p)
  have : SSet.KanComplex (pullback p p) := isFibrant_of_fibration (pullback.snd p p)
  have hsnd : IsWeakEquivalence (pullback.snd p p) :=
    IsWeakEquivalence.of_comp_left hδ (by rw [pullback.lift_snd]; exact hj)
  -- descent
  rw [← hjp]
  refine hj.comp (isWeakEquivalence_of_rlp_boundary_ι ?_)
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {a b} sq => ?_⟩
  suffices ∃ d : Δ[m] ⟶ hoPullback φ (𝟙 B),
      (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ d = a ∧ d ≫ p = b by
    obtain ⟨d, hd', hdp⟩ := this
    exact ⟨⟨{ l := d, fac_left := hd', fac_right := hdp }⟩⟩
  obtain ⟨C, hC₀, hC₁⟩ := exists_simplex_deformation.{u} m
  obtain ⟨c, hc⟩ := hs (SSet.π₀.mk (b.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨a₀, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hc
  have e : ∀ v : Fin 2, SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}) ≫
        (intervalVertex v : Δ[0] ⟶ Δ[1]) := fun v => (SSet.comp_const _ _).symm
  obtain ⟨G₁, hG₁, -⟩ := exists_lift_homotopy p 0
    (SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}) ≫ SSet.const a₀ ≫ j)
    (snd _ _ ≫ SSet.yonedaEquiv.symm γ.edge)
    (by rw [lift_snd_assoc, e 0]
        simp only [Category.assoc]
        rw [intervalVertex_zero_comp_edge, hjp, SSet.const_comp])
  obtain ⟨G₂, hG₂, -⟩ := exists_lift_homotopy p 0
    (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G₁) (C ≫ b)
    (by rw [Category.assoc, hG₁, lift_snd_assoc, e 1, Category.assoc,
          intervalVertex_one_comp_edge, SSet.comp_const, reassoc_of% hC₀, SSet.const_comp])
  generalize hc' : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G₂ = c
  have hcb : c ≫ p = b := by rw [← hc', Category.assoc, hG₂, reassoc_of% hC₁]
  obtain ⟨d, hd₁, hd₂⟩ := exists_lift_of_fibration_of_isWeakEquivalence hsnd
    (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex)
    (pullback.lift a ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ c)
      (by rw [Category.assoc, hcb, sq.w])) c (pullback.lift_snd _ _ _)
  refine ⟨d ≫ pullback.fst p p, by rw [reassoc_of% hd₁, pullback.lift_fst], ?_⟩
  rw [Category.assoc, pullback.condition, reassoc_of% hd₂, hcb]

section SimplicialSpaces

variable {Z Z' : SimplicialObject SSet.{u}}

/-- In a simplicial space with Kan levels, the inclusion of the space of invertible arrows, a
union of path components, is a Kan fibration. -/
theorem fibration_invSpace_ι (hZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) :
    Fibration (invSpace Z).ι := by
  rw [fibration_iff]
  intro P Q j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  constructor
  intro f σ sq
  obtain ⟨k, hk⟩ := exists_ne i
  have hs : SSet.yonedaEquiv σ ∈ (invSpace Z).obj (op ⦋n + 1⦌) := by
    intro v
    have hface : (Z _⦋1⦌).map (SimplexCategory.δ k).op (SSet.yonedaEquiv σ) =
        (f.app _ (SSet.horn.face i k hk)).1 := by
      have e₁ : Λ[n + 1, i].ι.app _ (SSet.horn.face i k hk) =
          SSet.yonedaEquiv (SSet.stdSimplex.δ k) := by
        rw [SSet.horn.face, ← SSet.yonedaEquiv_comp]
        rfl
      have e₂ : SSet.yonedaEquiv (SSet.stdSimplex.δ k ≫ σ) =
          (Z _⦋1⦌).map (SimplexCategory.δ k).op (SSet.yonedaEquiv σ) := by
        have h := SSet.stdSimplex.δ_comp_yonedaEquiv_symm (SSet.yonedaEquiv σ) k
        rw [Equiv.symm_apply_apply] at h
        rw [h, Equiv.apply_symm_apply]
        rfl
      have h := congrArg (fun ψ => ψ.app _ (SSet.horn.face i k hk)) sq.w
      simp only [NatTrans.comp_app] at h
      rw [← e₂, SSet.yonedaEquiv_comp, ← e₁]
      exact h.symm
    have h0 : IsInvertible Z
        (vertex (SSet.yonedaEquiv σ) ((SimplexCategory.δ k).toOrderHom 0)) := by
      rw [← vertex_map, hface]
      exact (f.app _ (SSet.horn.face i k hk)).2 0
    exact (isInvertible_congr_of_π₀_mk_eq hZ (π₀_mk_vertex_eq _ _ _)).1 h0
  have hr : SSet.Subcomplex.range σ ≤ invSpace Z := by
    rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
    exact hs
  exact ⟨⟨{ l := SSet.Subcomplex.lift σ hr
            fac_left := by
              rw [← cancel_mono (invSpace Z).ι, Category.assoc, SSet.Subcomplex.lift_ι, sq.w]
            fac_right := SSet.Subcomplex.lift_ι _ _ }⟩⟩

/-- When a map of simplicial spaces preserves and reflects invertible arrows, the space of
invertible arrows of its source is the pullback of that of its target. -/
theorem exists_isPullback_invSpace (φ : Z ⟶ Z') (h : ∀ e : (Z _⦋1⦌) _⦋0⦌,
      IsInvertible Z' ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e) ↔ IsInvertible Z e) :
    ∃ ψ : (invSpace Z : SSet.{u}) ⟶ (invSpace Z' : SSet.{u}),
      IsPullback ψ (invSpace Z).ι (invSpace Z').ι (φ.app (op ⦋1⦌)) := by
  have hr : SSet.Subcomplex.range ((invSpace Z).ι ≫ φ.app (op ⦋1⦌)) ≤ invSpace Z' :=
    range_le_invSpace _ fun t => (h _).2 (isInvertible_of_mem_invSpace t.2)
  refine ⟨SSet.Subcomplex.lift _ hr, IsPullback.of_forall_isPullback_app fun l =>
    (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩⟩
  · ext s
    rfl
  · exact fun s s' hs => Subtype.ext hs.2
  · intro t s hts
    have hts' : t.1 = (φ.app (op ⦋1⦌)).app l s := hts
    have hs : s ∈ (invSpace Z).obj l := fun v => by
      have key : (φ.app (op ⦋1⦌)).app (op ⦋0⦌)
          ((Z _⦋1⦌).map (SimplexCategory.const ⦋0⦌ l.unop v).op s) =
            (Z' _⦋1⦌).map (SimplexCategory.const ⦋0⦌ l.unop v).op t.1 := by
        rw [hts']
        exact NatTrans.naturality_apply (φ.app (op ⦋1⦌)) _ s
      refine (h ((Z _⦋1⦌).map (SimplexCategory.const ⦋0⦌ l.unop v).op s)).1 ?_
      rw [key]
      exact t.2 v
    exact ⟨⟨s, hs⟩, Subtype.ext hts'.symm, rfl⟩

/-- A map of complete Segal spaces that is fully faithful and meets every path component of
objects is a weak homotopy equivalence on the spaces of objects. -/
theorem isWeakEquivalence_app_zero_of_isCompleteSegalSpace (hZ : IsCompleteSegalSpace Z)
    (hZ' : IsCompleteSegalSpace Z') (φ : Z ⟶ Z')
    (hff : ∀ x y : (Z _⦋0⦌) _⦋0⦌, IsWeakEquivalence (mapSpace.map φ x y))
    (hs : Function.Surjective (SSet.mapπ₀ (φ.app (op ⦋0⦌)))) :
    IsWeakEquivalence (φ.app (op ⦋0⦌)) := by
  have := hZ.1.1 0
  have := hZ.1.1 1
  have := hZ'.1.1 0
  have := hZ'.1.1 1
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor (Z' _⦋0⦌) (Z' _⦋0⦌)
  have := kanComplex_invSpace hZ'.1.1
  let e : Z _⦋1⦌ ⟶ Z _⦋0⦌ ⊗ Z _⦋0⦌ := lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let e' : Z' _⦋1⦌ ⟶ Z' _⦋0⦌ ⊗ Z' _⦋0⦌ := lift (Z'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (Z'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let g : Z _⦋0⦌ ⊗ Z _⦋0⦌ ⟶ Z' _⦋0⦌ ⊗ Z' _⦋0⦌ := φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)
  have w : e ≫ g = φ.app (op ⦋1⦌) ≫ e' := by
    ext : 1 <;> simp [e, e', g]
  have hV : IsWeakEquivalence (hoPullback.map (f := e) (g := 𝟙 _) (f' := e') (g' := g)
      (φ.app (op ⦋1⦌)) (𝟙 _) g w rfl) :=
    isWeakEquivalence_hoPullback_map_of_fibres w fun c => by
      obtain ⟨x, y⟩ := c
      refine ⟨(x, y), rfl, lift (SSet.const x) (SSet.const y),
        lift (SSet.const ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x))
          (SSet.const ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)), ?_, ?_, hff x y⟩
      · ext : 1 <;> simp [g, SSet.const_comp]
      · rfl
  generalize hVdef : hoPullback.map (f := e) (g := 𝟙 _) (f' := e') (g' := g)
      (φ.app (op ⦋1⦌)) (𝟙 _) g w rfl = V at hV
  -- the arrows of the source are the base change of those of the target
  let v : Z _⦋1⦌ ⟶ hoPullback e' g := hoPullback.lift w.symm
  have hv : IsWeakEquivalence v := by
    have h : hoPullback.lift (a := 𝟙 _) (b := e) (f := e) (g := 𝟙 _) (by simp) ≫ V = v := by
      rw [← hVdef, hoPullback.lift_map]
      exact hoPullback.lift_congr _ (Category.id_comp _) (Category.comp_id _)
    exact h ▸ (isWeakEquivalence_hoPullback_lift_id e).comp hV
  obtain ⟨ψ, hψ⟩ := exists_isPullback_invSpace φ (isInvertible_map_iff_of_isSegalSpace hZ.1 hZ'.1
    φ hff)
  let k : (invSpace Z : SSet.{u}) ⟶ hoPullback ((invSpace Z').ι ≫ e') g :=
    hoPullback.lift (a := ψ) (b := (invSpace Z).ι ≫ e)
      (by rw [reassoc_of% hψ.w, Category.assoc, w])
  have sqR := (isPullback_hoPullback_map_fst (invSpace Z').ι e' g).flip
  have hk : IsWeakEquivalence k := by
    have := fibration_invSpace_ι hZ'.1.1
    have : SSet.KanComplex (hoPullback e' g) := kanComplex_hoPullback _ _
    have : Fibration (hoPullback.map (f := (invSpace Z').ι ≫ e') (g := g) (f' := e') (g' := g)
        (invSpace Z').ι (𝟙 _) (𝟙 _) (by simp) (by simp)) := fibration_of_isPullback sqR
    obtain ⟨c, hc₁, hc₂⟩ := hv.exists_homotopyInverse
    refine isWeakEquivalence_of_isPullback_of_homotopyInverse c hc₁ hc₂
      (q := (invSpace Z).ι) (IsPullback.of_right ?_ ?_ sqR)
    · rw [hoPullback.lift_fst, hoPullback.lift_fst]
      exact hψ
    · rw [hoPullback.lift_map, hoPullback.comp_lift]
      exact hoPullback.lift_congr _ hψ.w (Category.comp_id _)
  -- completeness
  have hdeg : ∀ (V : SimplicialObject SSet.{u}) (i : Fin 2),
      V.σ 0 ≫ V.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op = 𝟙 _ := fun V i => by
    have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ 0 = 𝟙 _ := Subsingleton.elim _ _
    rw [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h, op_id, V.map_id]
  have hd' : lift (𝟙 (Z' _⦋0⦌)) (𝟙 _) ≫ 𝟙 _ = toInvSpace Z' ≫ (invSpace Z').ι ≫ e' := by
    rw [← Category.assoc, toInvSpace_ι, Category.comp_id]
    ext : 1 <;> simp [e', hdeg]
  have hd : lift (𝟙 (Z _⦋0⦌)) (𝟙 _) = toInvSpace Z ≫ (invSpace Z).ι ≫ e := by
    rw [← Category.assoc, toInvSpace_ι]
    ext : 1 <;> simp [e, hdeg]
  refine isWeakEquivalence_of_isWeakEquivalence_diagonal (φ.app (op ⦋0⦌)) hs
    (by ext : 1 <;> simp) ?_
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_map (g := g) hZ'.2 (isWeakEquivalence_id _) hd'
      ((Category.comp_id _).trans (Category.id_comp _).symm)) ?_
  have eq : hoPullback.lift (a := φ.app (op ⦋0⦌)) (b := lift (𝟙 (Z _⦋0⦌)) (𝟙 _))
        (f := lift (𝟙 (Z' _⦋0⦌)) (𝟙 _)) (g := g) (by ext : 1 <;> simp [g]) ≫
      hoPullback.map (g := g) (g' := g) (toInvSpace Z') (𝟙 _) (𝟙 _) hd' (by simp) =
        toInvSpace Z ≫ k := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    refine hoPullback.lift_congr _ ?_ ?_
    · rw [← cancel_mono (invSpace Z').ι, Category.assoc, Category.assoc, toInvSpace_ι, hψ.w,
        ← Category.assoc, toInvSpace_ι]
      exact (φ.naturality (SimplexCategory.σ 0).op).symm
    · rw [Category.comp_id, hd]
  exact eq ▸ hZ.2.comp hk

/-- A map of Segal spaces that is a weak homotopy equivalence at the levels `0` and `1` is one at
every level. -/
theorem isWeakEquivalence_app_of_isSegalSpace (hZ : IsSegalSpace Z) (hZ' : IsSegalSpace Z')
    (φ : Z ⟶ Z') (h0 : IsWeakEquivalence (φ.app (op ⦋0⦌)))
    (h1 : IsWeakEquivalence (φ.app (op ⦋1⦌))) : ∀ m : ℕ, IsWeakEquivalence (φ.app (op ⦋m⦌))
  | 0 => h0
  | m + 1 => by
    have hm := isWeakEquivalence_app_of_isSegalSpace hZ hZ' φ h0 h1 m
    have := hZ.1 0
    have := hZ.1 1
    have := hZ.1 m
    have := hZ'.1 0
    have := hZ'.1 1
    have := hZ'.1 m
    have hl := (hZ.2 m 1).isWeakEquivalence_lift
    have hl' := (hZ'.2 m 1).isWeakEquivalence_lift
    have hm' := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hm h1 h0
      (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    refine IsWeakEquivalence.of_comp_right hl' ?_
    refine (congrArg IsWeakEquivalence ?_).mp (hl.comp hm')
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (φ.naturality _) (φ.naturality _)

end SimplicialSpaces

end HigherCat
