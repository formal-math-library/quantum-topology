import Canon.InfinityFoundations.ColimitCofinal
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.Cofinal.Sanity
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.Filtered.PathFibration
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp

/-!
# Tests for functors that are cofinal for colimits

* Agreement with cofinality by right fibrations on isomorphisms and on the least element of `Bool`.
* The canonical map between the two colimits is then an equivalence.
* A map that preserves colimit cocones and reflects the existence of colimits is cofinal for
  colimits; so are identities, isomorphisms and the inclusion of the end of an edge.
* A cofinal map gives the same least upper bounds in every preorder; the inclusion of the least
  element of `Bool` changes the colimit of the identity and is not cofinal.
* The inclusion of the start of an edge is not cofinal, though both colimits exist.
* The empty diagram has no colimit in a preorder without least element, so the map from the empty
  simplicial set to the point is not cofinal.
-/

namespace InfinityFoundations.ColimitCofinalSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

/-- The fold of the square onto the triangle: `(a, 0)` goes to `0` and `(a, 1)` to `a + 1`. -/
def squareFold : Δ[1] ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) where
  app m := ↾fun (x : (Δ[1] : SSet.{u}).obj m × (Δ[1] : SSet.{u}).obj m) =>
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i => if (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 0 then (0 : Fin 3)
          else ((SSet.stdSimplex.objEquiv x.1).toOrderHom i).succ,
        fun i j h => by
          have ha := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h
          have hb := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h
          dsimp only
          split_ifs with p q q
          · exact le_rfl
          · exact Fin.zero_le _
          · exact absurd (le_antisymm (hb.trans_eq q) (Fin.zero_le _)) p
          · exact Fin.succ_le_succ_iff.2 ha⟩)
  naturality _ _ _ := rfl

variable {C D : SSet.{u}}

/-- A map preserving colimit cocones and reflecting the existence of colimits is cofinal for
colimits. -/
theorem isCofinalForColimits_of_preserves (f : C ⟶ D)
    (hpres : ∀ (E : SSet.{u}) [E.Quasicategory] (h : D ⊗ Δ[1] ⟶ E) (x : E _⦋0⦌),
      InfinityCat.IsColimitCocone h x → InfinityCat.IsColimitCocone ((f ▷ Δ[1]) ≫ h) x)
    (hex : ∀ (E : SSet.{u}) [E.Quasicategory] (p : D ⟶ E),
      (∃ (h' : C ⊗ Δ[1] ⟶ E) (x' : E _⦋0⦌),
        SSet.ι₀ ≫ h' = f ≫ p ∧ InfinityCat.IsColimitCocone h' x') →
      ∃ (h : D ⊗ Δ[1] ⟶ E) (x : E _⦋0⦌), SSet.ι₀ ≫ h = p ∧ InfinityCat.IsColimitCocone h x) :
    IsCofinalForColimits f := fun E _ p ↦
  ⟨⟨fun ⟨h, x, hp, hh⟩ ↦ ⟨_, x, by rw [SSet.ι₀_comp_assoc, hp], hpres E h x hh⟩, hex E p⟩,
    fun h x _ hh ↦ hpres E h x hh⟩

/-- Along a map that is cofinal for colimits the canonical map `colim (f ≫ p) ⟶ colim p` is an
equivalence: an edge through which the restricted cocone factors is invertible. -/
theorem isInvertibleEdge_canonicalMap {f : C ⟶ D} (hf : IsCofinalForColimits f) {E : SSet.{u}}
    [E.Quasicategory] {p : D ⟶ E} {h : D ⊗ Δ[1] ⟶ E} {x : E _⦋0⦌} {h' : C ⊗ Δ[1] ⟶ E}
    {x' : E _⦋0⦌} (e : SSet.Edge x' x) (σ : C ⊗ Δ[2] ⟶ E) (hp : SSet.ι₀ ≫ h = p)
    (hh : InfinityCat.IsColimitCocone h x) (hh' : InfinityCat.IsColimitCocone h' x')
    (h₂ : (C ◁ SSet.stdSimplex.δ 2) ≫ σ = h')
    (h₀ : (C ◁ SSet.stdSimplex.δ 0) ≫ σ = snd C Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
    (h₁ : (C ◁ SSet.stdSimplex.δ 1) ≫ σ = (f ▷ Δ[1]) ≫ h) :
    InfinityCat.IsInvertibleEdge e := by
  refine InfinityCat.IsColimitCocone.isInvertibleEdge_of_cylinder hh' ((hf E p).2 h x hp hh)
    ((α_ C Δ[1] Δ[1]).hom ≫ (C ◁ squareFold) ≫ σ) e ?_ ?_ ?_ ?_
  · rw [← h₂]
    simp only [← Category.assoc]
    congr 1
  · rw [← h₀]
    simp only [← Category.assoc]
    congr 1
  · rw [← h₂]
    simp only [← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ rfl (InfinityCat.stdSimplex_hom_ext fun w ↦ ?_)
    obtain hw | hw := InfinityCat.prod_stdSimplex_one_vertex w
    all_goals rw [hw]
    all_goals exact SSet.stdSimplex.obj₀Equiv.injective rfl
  · rw [← h₁]
    simp only [← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ rfl (InfinityCat.stdSimplex_hom_ext fun w ↦ ?_)
    obtain hw | hw := InfinityCat.prod_stdSimplex_one_vertex w
    all_goals rw [hw]
    all_goals exact SSet.stdSimplex.obj₀Equiv.injective rfl

/-- An isomorphism is cofinal for colimits. -/
theorem isCofinalForColimits_iso (e : C ≅ D) : IsCofinalForColimits e.hom := by
  refine isCofinalForColimits_of_preserves _
    (fun E _ h x hh ↦ InfinityCat.IsColimitCocone.iso_comp e hh)
    (fun E _ p ⟨h', x', hp, hh⟩ ↦ ⟨_, x', ?_, InfinityCat.IsColimitCocone.iso_comp e.symm hh⟩)
  rw [SSet.ι₀_comp_assoc, hp, ← Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.id_comp]

/-- The identity is cofinal for colimits. -/
theorem isCofinalForColimits_id (D : SSet.{u}) : IsCofinalForColimits (𝟙 D) :=
  isCofinalForColimits_iso (Iso.refl D)

/-- The inclusion of the end of an edge is cofinal for colimits: a diagram on an edge has its value
at the end as colimit. -/
theorem isCofinalForColimits_end :
    IsCofinalForColimits (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have main : ∀ (E : SSet.{u}) [E.Quasicategory] (p : Δ[1] ⟶ E),
      ∃ (h : Δ[1] ⊗ Δ[1] ⟶ E) (y : E _⦋0⦌), SSet.ι₀ ≫ h = p ∧
        InfinityCat.IsColimitCocone h y ∧ InfinityCat.IsColimitCocone
          (((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ Δ[1]) ≫ h) y := by
    intro E _ p
    refine ⟨SSet.Eventual.intervalMax ≫ p, p.app _ (SSet.stdSimplex.obj₀Equiv.symm 1), ?_, ?_, ?_⟩
    · refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ p) ?_) (Category.id_comp p))
      ext m t
      exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ max_eq_left (Fin.zero_le _))))
    · refine InfinityCat.isColimitCocone_of_end_degenerate _ _ ?_ ?_ <;>
      · rw [← SSet.const_comp, ← Category.assoc]
        refine congrArg (· ≫ p) ?_
        ext m t
        refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun i ↦ ?_)))
        first
          | exact max_eq_right (Fin.le_last _)
          | exact max_eq_left (Fin.le_last _)
    · convert InfinityCat.isColimitCocone_const_stdSimplex_zero
        (p.app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) using 1
      rw [← SSet.const_comp, ← Category.assoc]
      refine congrArg (· ≫ p) ?_
      ext m t
      exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ max_eq_left (Fin.le_last _))))
  refine isCofinalForColimits_of_preserves _ (fun E _ h x hh ↦ ?_) (fun E _ p _ ↦ ?_)
  · obtain ⟨h₀, y, hp, hh₀, hj⟩ := main E (SSet.ι₀ ≫ h)
    exact hh₀.whiskerRight_of_colimit _ hj hh hp.symm
  · obtain ⟨h₀, y, hp, hh₀, -⟩ := main E p
    exact ⟨h₀, y, hp, hh₀⟩

/-- A map that is cofinal for colimits does not change least upper bounds in a partial order. -/
theorem exists_isLUB_iff_of_isCofinal {f : C ⟶ D} (hf : IsCofinalForColimits f)
    {R : Type u} [PartialOrder R] (p : D ⟶ nerve R) :
    (∃ x, IsLUB (Set.range fun d ↦ nerveEquiv (p.app (op ⦋0⦌) d)) x) ↔
      ∃ x, IsLUB (Set.range fun c ↦ nerveEquiv ((f ≫ p).app (op ⦋0⦌) c)) x := by
  have key : ∀ {A : SSet.{u}} (q : A ⟶ nerve R),
      (∃ x, IsLUB (Set.range fun a ↦ nerveEquiv (q.app (op ⦋0⦌) a)) x) ↔
        ∃ (h : A ⊗ Δ[1] ⟶ nerve R) (x : (nerve R) _⦋0⦌),
          SSet.ι₀ ≫ h = q ∧ InfinityCat.IsColimitCocone h x := by
    intro A q
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨h, hq, hh⟩ := InfinityCat.exists_isColimitCocone_nerve q x hx
      exact ⟨h, _, hq, hh⟩
    · rintro ⟨h, x, rfl, hh⟩
      obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
      exact ⟨x, ((InfinityCat.isColimitCocone_nerve_iff h x).1 hh).2⟩
  rw [key, key]
  exact (hf (nerve R) p).1

/-- The map from the empty simplicial set to a point is not cofinal: the integers have no least
element. -/
theorem not_isCofinalForColimits_of_isEmpty {C : SSet.{0}} [IsEmpty (C _⦋0⦌)]
    (f : C ⟶ Δ[0]) : ¬ IsCofinalForColimits f := by
  intro hf
  obtain ⟨x, -, hx⟩ := (exists_isLUB_iff_of_isCofinal hf (SSet.const (nerveEquiv.symm (0 : ℤ)))).1
    ⟨0, by rintro r ⟨d, rfl⟩; exact le_of_eq rfl,
      fun y hy ↦ hy ⟨SSet.stdSimplex.obj₀Equiv.symm 0, rfl⟩⟩
  have : x ≤ x - 1 := hx (by rintro r ⟨c, rfl⟩; exact isEmptyElim c)
  omega

/-- The inclusion of the least element of `Bool` changes the colimit of the identity: it is not
cofinal for colimits, although both colimits exist. -/
theorem not_isCofinalForColimits_bool :
    ¬ IsCofinalForColimits (SSet.const (nerveEquiv.symm false) : Δ[0] ⟶ nerve Bool) := by
  intro hf
  obtain ⟨h, hp, hh⟩ := InfinityCat.exists_isColimitCocone_nerve (𝟙 (nerve Bool)) true
    ⟨fun r _ ↦ Bool.le_true r, fun y hy ↦ hy ⟨nerveEquiv.symm true, rfl⟩⟩
  have hr := (InfinityCat.isColimitCocone_nerve_iff _ _).1 ((hf _ _).2 h _ hp hh)
  have hu : (true : Bool) ≤ false := hr.2.2 (by
    rintro r ⟨k, rfl⟩
    dsimp only
    rw [SSet.ι₀_comp_assoc, hp, Category.comp_id]
    exact le_of_eq rfl)
  exact absurd hu (by decide)

/-- The inclusion of the start of an edge is not cofinal for colimits: it loses the end, at which
the colimit of a diagram on the edge is taken. -/
theorem not_isCofinalForColimits_start :
    ¬ IsCofinalForColimits (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :
      (Δ[0] : SSet.{0}) ⟶ Δ[1]) := by
  intro hf
  let g : (Δ[1] : SSet.{0}) _⦋0⦌ → Bool := fun w ↦ decide (SSet.stdSimplex.obj₀Equiv w = 1)
  have hg : ∀ e : (Δ[1] : SSet.{0}) _⦋1⦌, g (Δ[1].δ 1 e) ≤ g (Δ[1].δ 0 e) := by
    intro e
    have he : SSet.stdSimplex.obj₀Equiv (Δ[1].δ 1 e) ≤ SSet.stdSimplex.obj₀Equiv (Δ[1].δ 0 e) :=
      SSet.stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
    dsimp only [g]
    revert he
    generalize SSet.stdSimplex.obj₀Equiv (Δ[1].δ 1 e) = a
    generalize SSet.stdSimplex.obj₀Equiv (Δ[1].δ 0 e) = b
    revert a b
    decide
  let p := InfinityCat.nerveHomMk g hg
  have hv : ∀ w, p.app _ w = nerveEquiv.symm (g w) := InfinityCat.nerveHomMk_app_zero g hg
  obtain ⟨h, hp, hh⟩ := InfinityCat.exists_isColimitCocone_nerve p true
    ⟨fun r _ ↦ Bool.le_true r, fun y hy ↦ hy ⟨SSet.stdSimplex.obj₀Equiv.symm 1, by
      simp only [hv, g, Equiv.apply_symm_apply, decide_true]⟩⟩
  have hr := (InfinityCat.isColimitCocone_nerve_iff _ _).1 ((hf _ _).2 h _ hp hh)
  have hu : (true : Bool) ≤ false := hr.2.2 (by
    rintro r ⟨k, rfl⟩
    dsimp only
    rw [SSet.ι₀_comp_assoc, hp]
    refine le_of_eq ((congrArg nerveEquiv (hv _)).trans ?_)
    change nerveEquiv (nerveEquiv.symm (g (SSet.stdSimplex.obj₀Equiv.symm 0))) = false
    simp only [g, Equiv.apply_symm_apply, Fin.zero_eq_one_iff, Nat.succ_ne_self, decide_false])
  exact absurd hu (by decide)

/-- Agreement with cofinality by right fibrations: isomorphisms are cofinal in both senses, and the
inclusion of the least element of `Bool` in neither. -/
theorem agrees_with_isCofinal :
    (∀ {C D : SSet.{u}} (e : C ≅ D),
      InfinityCat.IsCofinal e.hom ∧ IsCofinalForColimits e.hom) ∧
    ¬ InfinityCat.IsCofinal (SSet.const (nerveEquiv.symm false) : Δ[0] ⟶ nerve Bool) ∧
    ¬ IsCofinalForColimits (SSet.const (nerveEquiv.symm false) : Δ[0] ⟶ nerve Bool) := by
  refine ⟨fun e ↦ ⟨InfinityCat.CofinalSanity.isCofinal_of_isIso e.hom, isCofinalForColimits_iso e⟩,
    fun h ↦ ?_, not_isCofinalForColimits_bool⟩
  obtain ⟨s, hs⟩ := InfinityCat.CofinalSanity.exists_le_of_isCofinal h true
  have hs : true ≤ false := hs
  exact absurd hs (by decide)

end InfinityFoundations.ColimitCofinalSanity
