import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity

namespace FinalVertexExample

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open SSet SSet.FoundationsSanity

/-- A map of simplicial sets into `Δ¹` is determined by its values on vertices: the `i`-th vertex
of the image of an `n`-simplex is the image of its `i`-th vertex. -/
theorem hom_ext_stdSimplex_one {X : SSet.{u}} {f g : X ⟶ Δ[1]}
    (h : ∀ x : X _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  ext n x
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have hf := NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x
  have hg := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x
  have key : ∀ y : (Δ[1] : SSet.{u}) _⦋n⦌,
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op y) 0 = y i := fun _ => rfl
  have E := (hf.symm.trans (h _)).trans hg
  exact (key _).symm.trans ((congrArg (fun y : (Δ[1] : SSet.{u}) _⦋0⦌ => y 0) E).trans (key _))

/-- Two maps `Δ¹ × T ⟶ Δ¹` that agree on `{0} × T` and on `{1} × T` are equal: every vertex of
`Δ¹ × T` lies over the vertex `0` or the vertex `1` of `Δ¹`. -/
theorem hom_ext_prod {T : SSet.{u}} {f g : Δ[1] ⊗ T ⟶ Δ[1]}
    (h : ∀ j : Fin 2, lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 T) ≫ f =
      lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 T) ≫ g) : f = g := by
  refine hom_ext_stdSimplex_one fun x => ?_
  have e : ∀ k : Δ[1] ⊗ T ⟶ Δ[1], k.app _ x = yonedaEquiv (yonedaEquiv.symm x ≫ k) :=
    fun k => by rw [yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
  rw [e f, e g]
  generalize yonedaEquiv.symm x = s
  have hs : s = (s ≫ snd _ _) ≫ lift (const (stdSimplex.obj₀Equiv.symm
      (stdSimplex.obj₀Equiv (yonedaEquiv (s ≫ fst _ _))))) (𝟙 T) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, comp_const]
      rw [Equiv.symm_apply_apply, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    · simp only [Category.assoc, lift_snd, Category.comp_id]
  rw [hs]
  simp only [Category.assoc]
  rw [h]

/-- Any two maps into the fibre of the path object of `Δ¹` over `(c, 1)` are equal: their paths
have the same two ends, and a path in `Δ¹` is fixed by its ends. -/
theorem fibre_hom_ext (c : (Δ[1] : SSet.{u}) _⦋0⦌) {T : SSet.{u}}
    (a b : T ⟶ pullback (yonedaBifibration (Δ[1] : SSet.{u}))
      (lift (const c) (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)))) : a = b := by
  have ha := a ≫= pullback.condition
  have hb := b ≫= pullback.condition
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have key : ∀ (m : T ⟶ (ihom Δ[1]).obj Δ[1]) (t : (Δ[1] : SSet.{u}) _⦋0⦌),
      lift (const t) (𝟙 T) ≫ uncurry m = m ≫ lift (const t) (𝟙 _) ≫ (ihom.ev Δ[1]).app _ :=
    fun m t => by
      have k := curry_ev (uncurry m) t
      rw [curry_uncurry] at k
      exact k.symm
  refine uncurry_injective (hom_ext_prod fun j => ?_)
  rw [key, key]
  simp only [Category.assoc]
  fin_cases j
  · have h0a := ha =≫ fst _ _
    have h0b := hb =≫ fst _ _
    simp only [yonedaBifibration, Category.assoc, lift_fst, comp_const] at h0a h0b
    exact h0a.trans h0b.symm
  · have h1a := ha =≫ snd _ _
    have h1b := hb =≫ snd _ _
    simp only [yonedaBifibration, Category.assoc, lift_snd, comp_const] at h1a h1b
    exact h1a.trans h1b.symm

/-- For each vertex `c` of `Δ¹` there is a map `Δ¹ × T ⟶ Δ¹` that is constant at `c` on
`{0} × T` and constant at `1` on `{1} × T`: the projection when `c = 0`, the constant map at `1`
when `c = 1`. -/
theorem exists_path (c : (Δ[1] : SSet.{u}) _⦋0⦌) (T : SSet.{u}) :
    ∃ w : Δ[1] ⊗ T ⟶ Δ[1],
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ w = const c ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 T) ≫ w =
        const (stdSimplex.obj₀Equiv.symm 1) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective c
  fin_cases i
  · exact ⟨fst _ _, lift_fst _ _, lift_fst _ _⟩
  · exact ⟨const (stdSimplex.obj₀Equiv.symm 1), comp_const _ _, comp_const _ _⟩

/-- The fibre `Δ⁰ ×_{Δ¹} (Δ¹)^{Δ¹} ×_{Δ¹} {c}` of the path object of `Δ¹` over `(c, 1)` (the
paths in `Δ¹` from `c` to `1`) is terminal, for either vertex `c`. -/
noncomputable def isTerminalFibre (c : (Δ[1] : SSet.{u}) _⦋0⦌) :
    IsTerminal (pullback (yonedaBifibration (Δ[1] : SSet.{u}))
      (lift (const c) (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)))) :=
  IsTerminal.ofUniqueHom
    (fun T => pullback.lift (curry (exists_path c T).choose) (stdSimplex.isTerminalObj₀.from T)
      (by
        obtain ⟨h0, h1⟩ := (exists_path c T).choose_spec
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [yonedaBifibration, Category.assoc, lift_fst, curry_ev, h0, comp_const]
        · simp only [yonedaBifibration, Category.assoc, lift_snd, curry_ev, h1, comp_const]))
    (fun _ _ => fibre_hom_ext c _ _)

/-- Instance: the vertex `1 : Δ⁰ ⟶ Δ¹`, the inclusion of the terminal object of `[1]`, is final:
for every vertex `c` of `Δ¹` the ∞-category of arrows `c → 1` is a point, hence contractible.
Catalogue: rt-def-cofinal-functor. -/
theorem isFinal_vertex_one :
    IsFinal (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)) :=
  fun c => isContractible_of_isTerminal (isTerminalFibre c)

/-- Non-degeneracy: of the two vertices `Δ⁰ ⟶ Δ¹`, the vertex `1` is final and the vertex `0`
is not (there is no arrow `1 → 0`), so the example is neither an identity nor a map out of or
into a point that every predicate of this shape accepts.
Catalogue: rt-def-cofinal-functor. -/
theorem isFinal_vertex_one_not_vertex_zero :
    IsFinal (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)) ∧
      ¬ IsFinal (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)) :=
  ⟨isFinal_vertex_one, not_isFinal_vertex_zero⟩

end FinalVertexExample
