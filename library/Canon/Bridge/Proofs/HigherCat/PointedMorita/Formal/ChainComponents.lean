import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.ZigzagChain
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.StrictPaths

/-!
# A zigzag chain of families in its components at the identity

A natural family between two restrictions of one family is conjugate, by the paths of that family,
to an arrow between the restrictions of its chain at the identity operator.  In this way a zigzag
chain of families gives, in the weak calculus, a chain with a path between its two triangles, a
unit and a counit with sides given by that path, and whiskerings whose faces are exact.

## Main definitions and results

* `HigherCat.PointedMorita.WeakCalculus.Family.IsConjugate`: the conjugation.
* `HigherCat.PointedMorita.WeakCalculus.IsZigzag`: a unit and a counit up to paths.
* `HigherCat.PointedMorita.WeakCalculus.isZigzag_of_isZigzagChain`: the components.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.WeakCalculus

variable {E : WeakCalculus.{u}} {k m m' n : ℕ}

namespace Family

/-- The component at the identity of a natural family between the restrictions of `x` along `θ`
and `φ` is conjugate to `f₀` by the paths of `x`. -/
def IsConjugate (x : Family E n) (θ φ : ⦋m⦌ ⟶ ⦋n⦌) (f : FamilyHom E m) (f₀ : E.Mor m) : Prop :=
  f.dom = x.restrict θ ∧ f.cod = x.restrict φ ∧
    E.Commutes (x.cmp θ (𝟙 _)) (f.app (𝟙 _)) f₀ (x.cmp φ (𝟙 _))

/-- A natural family between restrictions of a family has a conjugate. -/
theorem exists_isConjugate (x : Family E n) (θ φ : ⦋m⦌ ⟶ ⦋n⦌) (f : FamilyHom E m)
    (hd : f.dom = x.restrict θ) (hc : f.cod = x.restrict φ) :
    ∃ f₀, x.IsConjugate θ φ f f₀ := by
  obtain ⟨f₀, -, -, h⟩ := exists_commutes (p := x.cmp θ (𝟙 _)) (a := f.app (𝟙 _))
    (x.isPath_cmp φ (𝟙 _)) (by rw [x.tgt_cmp, f.src_app, hd]; simp [Family.restrict])
    (by rw [f.tgt_app, hc, x.tgt_cmp]; simp [Family.restrict])
  exact ⟨f₀, hd, hc, h⟩

variable {x : Family E n} {θ φ χ : ⦋m⦌ ⟶ ⦋n⦌} {f g : FamilyHom E m} {f₀ g₀ : E.Mor m}

/-- Conjugates are unique. -/
theorem IsConjugate.unique (h : x.IsConjugate θ φ f f₀) (h' : x.IsConjugate θ φ f g₀) : f₀ = g₀ :=
  commutes_unique_left (x.isPath_cmp φ _) h.2.2 h'.2.2

/-- The source of a conjugate. -/
theorem IsConjugate.src_eq (h : x.IsConjugate θ φ f f₀) : E.src f₀ = E.res θ (x.pt (𝟙 _)) := by
  obtain ⟨h₁, h₂, e⟩ := h.2.2
  exact (E.src_comp _ _ h₂).symm.trans ((congrArg E.src e).symm.trans
    ((E.src_comp _ _ h₁).trans (x.src_cmp _ _)))

/-- The target of a conjugate. -/
theorem IsConjugate.tgt_eq (h : x.IsConjugate θ φ f f₀) : E.tgt f₀ = E.res φ (x.pt (𝟙 _)) := by
  obtain ⟨-, h₂, -⟩ := h.2.2
  exact h₂.trans (x.src_cmp _ _)

/-- The restriction of a conjugate is the conjugate of the restriction. -/
theorem IsConjugate.restrict (h : x.IsConjugate θ φ f f₀) (ψ : ⦋k⦌ ⟶ ⦋m⦌) :
    x.IsConjugate (ψ ≫ θ) (ψ ≫ φ) (f.restrict ψ) (E.resM ψ f₀) := by
  obtain ⟨hd, hc, hk⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · change f.dom.restrict ψ = _
    rw [hd]
    exact (E.families.res_res ψ θ x)
  · change f.cod.restrict ψ = _
    rw [hc]
    exact (E.families.res_res ψ φ x)
  · have hn := f.commutes_app ψ
    simp only [hd, hc, Family.restrict, Category.id_comp] at hn
    have hx := x.cmp_comp ψ θ (𝟙 _)
    have hy := x.cmp_comp ψ φ (𝟙 _)
    simp only [Category.comp_id] at hx hy
    have hp := (hk.resM ψ).paste hn
      (by rw [E.tgt_resM, x.tgt_cmp, x.src_cmp, Category.comp_id])
      (by rw [E.tgt_resM, x.tgt_cmp, x.src_cmp, Category.comp_id])
    rw [hx, hy] at hp
    change E.Commutes _ (f.app (𝟙 _ ≫ ψ)) _ _
    rwa [Category.id_comp]

/-- The conjugate of a composite is the composite of the conjugates. -/
theorem IsConjugate.comp (hf : x.IsConjugate θ φ f f₀) (hg : x.IsConjugate φ χ g g₀)
    (h : f.cod = g.dom) :
    ∃ h₀ : E.tgt f₀ = E.src g₀, x.IsConjugate θ χ (f.comp g h) (E.comp f₀ g₀ h₀) :=
  ⟨hf.tgt_eq.trans hg.src_eq.symm, hf.1, hg.2.1,
    hf.2.2.comp hg.2.2 (by rw [f.tgt_app, g.src_app, h]) _⟩

/-- The conjugate of an identity between equal operators is the identity. -/
theorem IsConjugate.eq_one (h : x.IsConjugate θ θ f f₀) (hf : E.families.IsOne f) :
    f₀ = E.one (E.res θ (x.pt (𝟙 _))) := by
  refine h.unique ⟨h.1, h.2.1, ?_⟩
  have e : f.app (𝟙 _) = E.one (x.pt θ) := by
    rw [congrArg (fun w : FamilyHom E m => w.app (𝟙 _)) hf]
    change E.one (f.dom.pt (𝟙 _)) = _
    rw [h.1]
    simp [Family.restrict]
  rw [e]
  exact SquareData.commutes_one_self (x.src_cmp _ _)
    ((x.tgt_cmp _ _).trans (congrArg x.pt (Category.comp_id θ)))

/-- The conjugate of an identity is a path. -/
theorem IsConjugate.isPath (h : x.IsConjugate θ φ f f₀) (hf : E.families.IsOne f) :
    E.IsPath f₀ := by
  have hp := x.isPath_cmp φ (𝟙 _)
  obtain ⟨h₁, h₂, e⟩ := h.2.2
  have ha : E.IsPath (f.app (𝟙 _)) := by
    rw [congrArg (fun w : FamilyHom E m => w.app (𝟙 _)) hf]
    exact E.isPath_one _
  have k : E.tgt (E.comp f₀ (x.cmp φ (𝟙 _)) h₂) = E.src (E.symmPath hp) := by
    rw [E.tgt_comp, src_symmPath]
  have e' : f₀ = E.comp (E.comp _ _ h₂) (E.symmPath hp) k := by
    rw [E.assoc _ _ _ h₂ (src_symmPath hp).symm, E.comp_congr rfl (comp_symmPath hp _),
      E.comp_one']
  rw [e']
  exact E.isPath_comp k (e ▸ E.isPath_comp h₁ (x.isPath_cmp _ _) ha) (isPath_symmPath hp)

/-- A conjugate of an invertible natural family is invertible. -/
theorem IsConjugate.isIso (h : x.IsConjugate θ φ f f₀) (hf : E.families.IsIso f) : E.IsIso f₀ :=
  (isIso_iff_of_commutes (x.isPath_cmp _ _) (x.isPath_cmp _ _) h.2.2).1
    ((families_isIso_iff E f).1 hf)

/-- A conjugate of a natural family with a section has a section. -/
theorem IsConjugate.isSplitEpi (h : x.IsConjugate θ φ f f₀) (hf : E.families.IsSplitEpi f) :
    E.IsSplitEpi f₀ := by
  obtain ⟨g, hg, e⟩ := hf
  have hd : g.dom = x.restrict φ := by
    have e' := congrArg (fun w : FamilyHom E m => w.dom) e
    exact e'.trans h.2.1
  obtain ⟨g₀, hg₀⟩ := x.exists_isConjugate φ θ g hd (hg.trans h.1)
  obtain ⟨k₀, hk⟩ := hg₀.comp h hg
  exact ⟨g₀, k₀, (hk.eq_one (.of_eq e)).trans (congrArg E.one h.tgt_eq.symm)⟩

/-- The conjugate between other operators with the same restricted source differs by the
conjugate of an identity. -/
theorem IsConjugate.eq_comp {θ' : ⦋m⦌ ⟶ ⦋n⦌} {c₀ : E.Mor m}
    (hj : x.IsConjugate θ' θ (FamilyHom.id (x.restrict θ)) g₀) (hf : x.IsConjugate θ φ f f₀)
    (h : x.IsConjugate θ' φ f c₀) : ∃ k, c₀ = E.comp g₀ f₀ k := by
  obtain ⟨k, hk⟩ := hj.comp hf hf.1.symm
  have e : (FamilyHom.id (x.restrict θ)).comp f hf.1.symm = f :=
    SquareData.one_comp' E.families hf.1.symm
  exact ⟨k, h.unique (e ▸ hk)⟩

end Family

/-- A chain whose last triangle is joined to its first by a path `q`, with a unit and a counit
whose sides are identities or inverse to the sides of `q`, and with whiskerings whose faces are
exact, those at the copies along `q`;
the first zigzag invertible and the second with a section. -/
structure IsZigzag (E : WeakCalculus.{u}) (ω : E.Ob 4) (q : E.Mor 2) (η ε : E.Mor 1) : Prop where
  isPath_copy : E.IsPath q
  src_copy : E.src q = E.res (vtx ![2, 3, 4]) ω
  tgt_copy : E.tgt q = E.res (vtx ![0, 1, 2]) ω
  src_unit : E.src η = E.res (vtx ![1, 1]) ω
  tgt_unit : E.tgt η = E.res (vtx ![1, 3]) ω
  unit_sides : E.resM (vtx ![0]) η = E.one (E.res (vtx ![1]) ω) ∧
    ∃ h, E.comp (E.resM (vtx ![1]) η) (E.resM (vtx ![1]) q) h = E.one (E.res (vtx ![1]) ω)
  src_counit : E.src ε = E.res (vtx ![0, 2]) ω
  tgt_counit : E.tgt ε = E.res (vtx ![2, 2]) ω
  counit_sides : (∃ h, E.comp (E.resM (vtx ![0]) ε) (E.resM (vtx ![0]) q) h =
    E.one (E.res (vtx ![0]) ω)) ∧ E.resM (vtx ![1]) ε = E.one (E.res (vtx ![2]) ω)
  right_zigzag : ∃ W V : E.Mor 2,
    E.src W = E.res (vtx ![0, 1, 1]) ω ∧ E.tgt W = E.res (vtx ![0, 1, 3]) ω ∧
    E.resM (vtx ![0, 1]) W = E.one (E.res (vtx ![0, 1]) ω) ∧ E.resM (vtx ![1, 2]) W = η ∧
    E.src V = E.res (vtx ![0, 2, 3]) ω ∧ E.tgt V = E.res (vtx ![2, 2, 3]) ω ∧
    E.resM (vtx ![0, 1]) V = ε ∧ E.resM (vtx ![1, 2]) V = E.one (E.res (vtx ![2, 3]) ω) ∧
    ∀ k, E.IsIso (E.comp (E.resM (vtx ![0, 2]) W) (E.resM (vtx ![0, 2]) V) k)
  left_zigzag : ∃ W V : E.Mor 2,
    E.src W = E.res (vtx ![3, 3, 4]) ω ∧ E.tgt W = E.res (vtx ![1, 3, 4]) ω ∧
    (∃ h, E.resM (vtx ![0, 1]) W = E.comp (E.resM (vtx ![1, 1]) q) η h) ∧
    E.resM (vtx ![1, 2]) W = E.one (E.res (vtx ![3, 4]) ω) ∧
    E.src V = E.res (vtx ![1, 2, 4]) ω ∧ E.tgt V = E.res (vtx ![1, 2, 2]) ω ∧
    E.resM (vtx ![0, 1]) V = E.one (E.res (vtx ![1, 2]) ω) ∧
    (∃ h, E.resM (vtx ![1, 2]) V = E.comp (E.resM (vtx ![0, 2]) q) ε h) ∧
    ∀ k, E.IsSplitEpi (E.comp (E.resM (vtx ![0, 2]) W) (E.resM (vtx ![0, 2]) V) k)

/-- The components at the identity of a zigzag chain of families form a zigzag, conjugate to it. -/
theorem isZigzag_of_isZigzagChain {x : Family E 4} {η ε : FamilyHom E 1}
    (h : E.families.IsZigzagChain x η ε)
    (hx : x.restrict (vtx ![2, 3, 4]) = x.restrict (vtx ![0, 1, 2])) :
    ∃ (q : E.Mor 2) (η₀ ε₀ : E.Mor 1), E.IsZigzag (x.pt (𝟙 _)) q η₀ ε₀ := by
  obtain ⟨q, hq⟩ := x.exists_isConjugate (vtx ![2, 3, 4]) (vtx ![0, 1, 2])
    (FamilyHom.id (x.restrict (vtx ![0, 1, 2]))) hx.symm rfl
  obtain ⟨η₀, hη⟩ := x.exists_isConjugate (vtx ![1, 1]) (vtx ![1, 3]) η h.src_unit h.tgt_unit
  obtain ⟨ε₀, hε⟩ := x.exists_isConjugate (vtx ![0, 2]) (vtx ![2, 2]) ε h.src_counit h.tgt_counit
  have hη₀ := hη.restrict (vtx ![0])
  have hη₁ := hη.restrict (vtx ![1])
  have hε₀ := hε.restrict (vtx ![0])
  have hε₁ := hε.restrict (vtx ![1])
  have hq₀ := hq.restrict (vtx ![0])
  have hq₁ := hq.restrict (vtx ![1])
  simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at hη₀ hη₁ hε₀ hε₁ hq₀ hq₁
  refine ⟨q, η₀, ε₀, hq.isPath (SquareData.isOne_one (C := E.families) _), hq.src_eq, hq.tgt_eq,
    hη.src_eq, hη.tgt_eq, ⟨hη₀.eq_one h.unit_sides.1, ?_⟩,
    hε.src_eq, hε.tgt_eq, ⟨?_, hε₁.eq_one h.counit_sides.2⟩, ?_, ?_⟩
  · obtain ⟨k, c⟩ := hη₁.comp hq₁ (hη₁.2.1.trans hq₁.1.symm)
    refine ⟨k, c.eq_one (.of_eq (x := x.restrict (vtx ![1])) ?_)⟩
    refine (SquareData.IsOne.comp_left (C := E.families) (n := 0)
      (g := FamilyHom.restrict (vtx ![1]) (FamilyHom.id (x.restrict (vtx ![0, 1, 2]))))
      h.unit_sides.2 (hη₁.2.1.trans hq₁.1.symm)).trans ?_
    exact congrArg FamilyHom.id ((E.families.res_res _ _ x).trans
      (congrArg (E.families.res · x) (by decide)))
  · obtain ⟨k, c⟩ := hε₀.comp hq₀ (hε₀.2.1.trans hq₀.1.symm)
    refine ⟨k, c.eq_one (.of_eq (x := x.restrict (vtx ![0])) ?_)⟩
    refine (SquareData.IsOne.comp_left (C := E.families) (n := 0)
      (g := FamilyHom.restrict (vtx ![0]) (FamilyHom.id (x.restrict (vtx ![0, 1, 2]))))
      h.counit_sides.1 (hε₀.2.1.trans hq₀.1.symm)).trans ?_
    exact congrArg FamilyHom.id ((E.families.res_res _ _ x).trans
      (congrArg (E.families.res · x) (by decide)))
  · obtain ⟨W, V, hWs, hWt, hW₀, hW₁, hVs, hVt, hV₀, hV₁, hz⟩ := h.right_zigzag
    obtain ⟨W₀, hW⟩ := x.exists_isConjugate _ _ W hWs hWt
    obtain ⟨V₀, hV⟩ := x.exists_isConjugate _ _ V hVs hVt
    refine ⟨W₀, V₀, hW.src_eq, hW.tgt_eq, ?_, ?_, hV.src_eq, hV.tgt_eq, ?_, ?_, fun k => ?_⟩
    · have c := hW.restrict (vtx ![0, 1])
      simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at c
      exact c.eq_one hW₀
    · have c := hW.restrict (vtx ![1, 2])
      simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at c
      exact c.unique (cast (congrArg (fun f => x.IsConjugate _ _ f η₀) hW₁.symm) hη)
    · have c := hV.restrict (vtx ![0, 1])
      simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at c
      exact c.unique (cast (congrArg (fun f => x.IsConjugate _ _ f ε₀) hV₀.symm) hε)
    · have c := hV.restrict (vtx ![1, 2])
      simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at c
      exact c.eq_one hV₁
    · have cW := hW.restrict (vtx ![0, 2])
      have cV := hV.restrict (vtx ![0, 2])
      simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at cW cV
      obtain ⟨_, c⟩ := cW.comp cV (cW.2.1.trans cV.1.symm)
      exact c.isIso (hz (cW.2.1.trans cV.1.symm))
  · obtain ⟨W, V, hWs, hWt, hW₀, hW₁, hVs, hVt, hV₀, hV₁, hz⟩ := h.left_zigzag
    obtain ⟨W₀, hW⟩ := x.exists_isConjugate _ _ W hWs hWt
    obtain ⟨V₀, hV⟩ := x.exists_isConjugate _ _ V hVs hVt
    refine ⟨W₀, V₀, hW.src_eq, hW.tgt_eq, ?_, ?_, hV.src_eq, hV.tgt_eq, ?_, ?_, fun k => ?_⟩
    · have c := hW.restrict (vtx ![0, 1])
      simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at c
      have j := hq.restrict (vtx ![1, 1])
      simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at j
      have hi : (FamilyHom.id (x.restrict (vtx ![0, 1, 2]))).restrict (vtx ![1, 1]) =
          FamilyHom.id (x.restrict (vtx ![1, 1])) :=
        congrArg FamilyHom.id ((E.families.res_res _ _ x).trans
          (congrArg (E.families.res · x) (by decide)))
      rw [hi] at j
      exact j.eq_comp hη (cast (congrArg (fun f => x.IsConjugate _ _ f _) hW₀) c)
    · have c := hW.restrict (vtx ![1, 2])
      simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at c
      exact c.eq_one hW₁
    · have c := hV.restrict (vtx ![0, 1])
      simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at c
      exact c.eq_one hV₀
    · have c := hV.restrict (vtx ![1, 2])
      simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at c
      have j := hq.restrict (vtx ![0, 2])
      simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at j
      have hi : (FamilyHom.id (x.restrict (vtx ![0, 1, 2]))).restrict (vtx ![0, 2]) =
          FamilyHom.id (x.restrict (vtx ![0, 2])) :=
        congrArg FamilyHom.id ((E.families.res_res _ _ x).trans
          (congrArg (E.families.res · x) (by decide)))
      rw [hi] at j
      exact j.eq_comp hε (cast (congrArg (fun f => x.IsConjugate _ _ f _) hV₁) c)
    · have cW := hW.restrict (vtx ![0, 2])
      have cV := hV.restrict (vtx ![0, 2])
      simp only [vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val] at cW cV
      obtain ⟨_, c⟩ := cW.comp cV (cW.2.1.trans cV.1.symm)
      exact c.isSplitEpi (hz (cW.2.1.trans cV.1.symm))

end HigherCat.PointedMorita.WeakCalculus
