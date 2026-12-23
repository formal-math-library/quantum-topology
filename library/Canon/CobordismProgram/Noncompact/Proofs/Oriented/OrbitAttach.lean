import Canon.CobordismLow.Structured.Proofs.Frames.OrbitsOverLocal
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.OrbitCells
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.OrbitPushout

/-!
# Attaching cells to orbits of diagrams with an action

A simplicial group acts on two diagrams, on a space of parameters `Q` all of whose boundaries
have fillers and, freely, on `P`.  When the second diagram is, up to a local equivariant map, the
first with cells with parameters in `Q` attached, the orbits of the second paired with `P` are, up
to a local map, those of the first with the cells attached with parameters the orbits of `P`.
With framed bordisms and the frames of a bundle this is the passage from cells attached to framed
bordisms to cells attached to bordisms with the structure of the bundle.

## Main results

* `CobordismProgram.Oriented.isLocal_orbits_map`: orbits keep local equivariant maps.
* `CobordismProgram.Oriented.exists_orbits_attached`: attached cells in the orbits.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (Diagram Index IsLocal)

noncomputable section

namespace CobordismProgram.Oriented

variable {N : ℕ} {G P Q : SSet.{0}} [GrpObj G] [ModObj G P] [ModObj G Q]

attribute [local instance] paramModObj isModHom_param_map isModHom_param_whiskerRight

section LocalMap

variable {F F₁ : Diagram N} [∀ d, ModObj G (F.obj d)] [∀ d, ModObj G (F₁.obj d)]
  [∀ (d d' : Index N) (f : d ⟶ d'), IsModHom G (F.map f)]
  [∀ (d d' : Index N) (f : d ⟶ d'), IsModHom G (F₁.map f)]
  [IsModHom G (𝟙 P)] [SSet.KanComplex (orbitSSet G P)]

/-- **Orbits keep local maps**: an equivariant map which is local gives a local map of orbits
paired with a free simplicial set. -/
theorem isLocal_orbits_map
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c ↦ smulApp G P g p)
    (t : F ⟶ F₁) [∀ d, IsModHom G (t.app d)] (ht : IsLocal t) :
    IsLocal (CobordismLow.PairOrbit.map (G := G) t (𝟙 P)) := fun C hC ↦ by
  refine CobordismLow.PairOrbit.isWeakEquivalence_precomp_map t (𝟙 P) _ hfree hC.kan (ht C hC) ?_
  rw [show CobordismLow.orbitMap (G := G) (𝟙 P) = 𝟙 _ from ?_]
  · exact isWeakEquivalence_of_isIso _
  · ext c u
    induction u using Quot.ind with
    | _ p => rfl

end LocalMap

variable [IsModHom G (𝟙 P)] {A B : Diagram N} {F₀ F₁ : Diagram N}

/-- The orbits of an injective map of cells with parameters are injective. -/
theorem mono_orbits_whiskerRight (i : B ⟶ A) [Mono i] :
    Mono (CobordismLow.PairOrbit.map (G := G) (Functor.whiskerRight i (tensorRight Q)) (𝟙 P)) := by
  have : ∀ d, Mono ((CobordismLow.PairOrbit.map (G := G) (Functor.whiskerRight i (tensorRight Q))
      (𝟙 P)).app d) := fun d ↦ by
    have : ∀ L, Mono (((CobordismLow.PairOrbit.map (G := G)
        (Functor.whiskerRight i (tensorRight Q)) (𝟙 P)).app d).app L) := fun L ↦ by
      refine (mono_iff_injective _).2 fun z w e ↦ ?_
      have hi : Function.Injective ((i.app d).app L) := (mono_iff_injective _).1 inferInstance
      induction z using Quot.ind with
      | _ z =>
        induction w using Quot.ind with
        | _ w =>
          obtain ⟨g, hg⟩ := CobordismLow.PairOrbit.rel_of_mk_eq (G := G)
            (F := A ⋙ tensorRight Q) (S := P)
            (z := ((((i.app d).app L z.1.1, z.1.2) : ((A ⋙ tensorRight Q).obj d).obj L), z.2))
            (w := ((((i.app d).app L w.1.1, w.1.2) : ((A ⋙ tensorRight Q).obj d).obj L), w.2)) e
          refine Quot.sound ⟨g, Prod.ext (Prod.ext ?_ ?_) ?_⟩
          · exact hi (congrArg (fun v ↦ v.1.1) hg :)
          · exact (congrArg (fun v ↦ v.1.2) hg :)
          · exact (congrArg (fun v ↦ v.2) hg :)
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

variable [∀ d, ModObj G (F₀.obj d)] [∀ d, ModObj G (F₁.obj d)]
  [∀ (d d' : Index N) (f : d ⟶ d'), IsModHom G (F₀.map f)]
  [∀ (d d' : Index N) (f : d ⟶ d'), IsModHom G (F₁.map f)]
  [SSet.KanComplex (orbitSSet G P)]

/-- **Cells attached in the orbits.** When `F₁` is up to the local map `e` the diagram `F₀` with
the cells `A` with parameters in `Q` attached along `B`, all maps being equivariant, its orbits
paired with `P` are up to a local map those of `F₀` with the cells attached with parameters the
orbits of `P`, through an equivariant map `h` from `P` to `Q`. -/
theorem exists_orbits_attached
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c ↦ smulApp G P g p)
    (hQ : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{0}) ⟶ Q), ∃ g : Δ[n] ⟶ Q, ∂Δ[n].ι ≫ g = f)
    (h : P ⟶ Q) [IsModHom G h] (i : B ⟶ A) [Mono i]
    {Z : Diagram N} {ψ : B ⋙ tensorRight Q ⟶ F₀} {a : F₀ ⟶ Z}
    {c : A ⋙ tensorRight Q ⟶ Z} {e : Z ⟶ F₁}
    [∀ d, IsModHom G (ψ.app d)]
    (sq : IsPushout ψ (Functor.whiskerRight i (tensorRight Q)) a c) (he : IsLocal e)
    {t : F₀ ⟶ F₁} {φ : A ⋙ tensorRight Q ⟶ F₁} [∀ d, IsModHom G (t.app d)]
    [∀ d, IsModHom G (φ.app d)] (ha : a ≫ e = t) (hc : c ≫ e = φ) :
    ∃ (Z' : Diagram N) (a' : CobordismLow.PairOrbit.diagram G F₀ P ⟶ Z')
      (c' : A ⋙ tensorRight (orbitSSet G P) ⟶ Z')
      (e' : Z' ⟶ CobordismLow.PairOrbit.diagram G F₁ P),
      IsPushout (cellOrbits h B ≫ CobordismLow.PairOrbit.map (G := G) ψ (𝟙 P))
          (Functor.whiskerRight i (tensorRight (orbitSSet G P))) a' c' ∧
        IsLocal e' ∧ a' ≫ e' = CobordismLow.PairOrbit.map (G := G) t (𝟙 P) ∧
        c' ≫ e' = cellOrbits h A ≫ CobordismLow.PairOrbit.map (G := G) φ (𝟙 P) := by
  let _ : ∀ d, ModObj G (Z.obj d) := pushoutModObj G sq
  have : ∀ d, IsModHom G (a.app d) := fun d ↦ (isModHom_pushoutModObj G sq d).1
  have : ∀ d, IsModHom G (c.app d) := fun d ↦ (isModHom_pushoutModObj G sq d).2
  have : ∀ (d d' : Index N) (f : d ⟶ d'), IsModHom G (Z.map f) :=
    fun d d' f ↦ isModHom_pushout_map G sq f
  have : ∀ d, IsModHom G (e.app d) := fun d ↦ by
    refine (isModHom_iff_smulApp G _ _ _).2 fun L g z ↦ ?_
    have hea : ∀ x, (e.app d).app L ((a.app d).app L x) = (t.app d).app L x := fun x ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app ha d) L) x
    have hec : ∀ y, (e.app d).app L ((c.app d).app L y) = (φ.app d).app L y := fun y ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hc d) L) y
    rcases exists_of_isPushout sq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [← CobordismLow.app_smulApp (a.app d), hea, hea, CobordismLow.app_smulApp (t.app d)]
    · rw [← CobordismLow.app_smulApp (c.app d), hec, hec, CobordismLow.app_smulApp (φ.app d)]
  have := mono_orbits_whiskerRight (G := G) (P := P) (Q := Q) i
  let sq' := isPushout_orbits G P sq
  let top := cellOrbits h B ≫ CobordismLow.PairOrbit.map (G := G) ψ (𝟙 P)
  let left := Functor.whiskerRight i (tensorRight (orbitSSet G P))
  have hw : top ≫ CobordismLow.PairOrbit.map (G := G) a (𝟙 P) =
      left ≫ cellOrbits h A ≫ CobordismLow.PairOrbit.map (G := G) c (𝟙 P) := by
    rw [← Category.assoc left, cellOrbits_natural, Category.assoc, Category.assoc, sq'.w]
  let pz := IsPushout.of_hasPushout top left
  have : Mono left := by
    have : ∀ d, Mono (left.app d) := fun d ↦ by
      have : ∀ L, Mono ((left.app d).app L) := fun L ↦ by
        refine (mono_iff_injective _).2 fun z w e ↦ Prod.ext ?_ (congrArg Prod.snd e :)
        exact (mono_iff_injective _).1 (inferInstance : Mono ((i.app d).app L))
          (congrArg Prod.fst e :)
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  let s := pz.desc (CobordismLow.PairOrbit.map (G := G) a (𝟙 P))
    (cellOrbits h A ≫ CobordismLow.PairOrbit.map (G := G) c (𝟙 P)) hw
  have hs : IsLocal s := IsLocal.pushout_map pz sq' (p := cellOrbits h B) (q := 𝟙 _)
    (r := cellOrbits h A) (s := s) (Category.comp_id _) (cellOrbits_natural h i)
    (by rw [pz.inl_desc, Category.id_comp]) (pz.inr_desc _ _ _)
    (CobordismLow.Local.isLocal_of_levelwise (isWeakEquivalence_cellOrbits_app h hfree hQ B))
    (CobordismLow.Local.isLocal_of_isIso _)
    (CobordismLow.Local.isLocal_of_levelwise (isWeakEquivalence_cellOrbits_app h hfree hQ A))
  refine ⟨_, pushout.inl top left, pushout.inr top left,
    s ≫ CobordismLow.PairOrbit.map (G := G) e (𝟙 P), pz,
    hs.comp (isLocal_orbits_map hfree e he), ?_, ?_⟩
  · rw [pz.inl_desc_assoc]
    subst ha
    ext d L z
    induction z using Quot.ind with
    | _ z => rfl
  · rw [pz.inr_desc_assoc, Category.assoc]
    subst hc
    congr 1
    ext d L z
    induction z using Quot.ind with
    | _ z => rfl

end CobordismProgram.Oriented
