import Canon.CategoryTheory.MorphismProperty.AlgebraicWeakFactorizationSystem

universe w' w v u

namespace CategoryTheory

open MorphismProperty

variable (C : Type u) [Category.{v} C]

namespace AlgebraicWeakFactorizationSystem

variable {C} (A : AlgebraicWeakFactorizationSystem C)

/-- The canonical lift of a `C`-coalgebra `(i, s)` against an `F`-algebra `(f, t)` along a square
`sq = (u, v) : i ⟶ f`: the composite `t ∘ E(u, v) ∘ s`.
Original citation: Riehl, Categorical Homotopy Theory, Lemma 12.4.7.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §2.3, (2.10); Garner, Understanding the
small object argument, arXiv:0712.0724; Riehl, Monoidal algebraic model structures, arXiv:1109.2883
(auxiliary; the standard notion is `GeneratedBy`).
Catalogue: ht-def-cofibrantly-generated-weak-factorization-system-2. -/
def coalgebraLift (c : A.toComonad.Coalgebra) (B : A.toMonad.Algebra) (sq : c.A ⟶ B.A) :
    c.A.right ⟶ B.A.left :=
  c.a.right ≫ A.fact.Z.map sq ≫ B.a.left

/-- The coherent lifts against `J` of the carrier of an `F`-algebra `B`, given a functor
`K : D ⥤ C-coalg` over `Arrow C` lifting `J`: the canonical lifts of Lemma 12.4.7 of the
coalgebras `K d` against `B`, carried along the isomorphism `e : K ⋙ forget ≅ J`.
Original citation: Riehl, Categorical Homotopy Theory, Lemma 12.4.7.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, (2.10), Definition 2.25 and (2.27)
(auxiliary; the standard notion is `GeneratedBy`).
Catalogue: ht-def-cofibrantly-generated-weak-factorization-system-2. -/
def coalgebraCoherentLifts {D : Type w} [Category.{w'} D] {J : D ⥤ Arrow C}
    (K : D ⥤ A.toComonad.Coalgebra) (e : K ⋙ A.toComonad.forget ≅ J) (B : A.toMonad.Algebra) :
    J.CoherentLifts B.A.hom where
  lift d sq := (e.inv.app d).right ≫ A.coalgebraLift (K.obj d) B (e.hom.app d ≫ sq)
  fac_left d sq := by
    have L : ∀ (c : A.toComonad.Coalgebra) (s : c.A ⟶ B.A),
        c.A.hom ≫ A.coalgebraLift c B s = s.left := by
      intro c s
      have hs : c.a.left = 𝟙 _ :=
        (Category.comp_id _).symm.trans (congrArg Arrow.Hom.left c.counit)
      have hw : c.A.hom ≫ c.a.right = A.fact.i.app c.A :=
        (Arrow.w c.a).symm.trans ((congrArg (· ≫ _) hs).trans (Category.id_comp _))
      have hi : A.fact.i.app c.A ≫ A.fact.Z.map s = s.left ≫ A.fact.i.app B.A :=
        (A.fact.i.naturality s).symm
      have ht : A.fact.i.app B.A ≫ B.a.left = 𝟙 _ := congrArg Arrow.Hom.left B.unit
      show c.A.hom ≫ c.a.right ≫ A.fact.Z.map s ≫ B.a.left = s.left
      exact (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ (A.fact.Z.map s ≫ B.a.left)) hw).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ B.a.left) hi).trans <|
        (Category.assoc _ _ _).trans <| (congrArg (s.left ≫ ·) ht).trans (Category.comp_id _)
    have w : (e.inv.app d).left ≫ (K.obj d).A.hom = (J.obj d).hom ≫ (e.inv.app d).right :=
      Arrow.w (e.inv.app d)
    have he : (e.inv.app d).left ≫ (e.hom.app d).left = 𝟙 _ :=
      congrArg Arrow.Hom.left (e.inv_hom_id_app d)
    calc (J.obj d).hom ≫ (e.inv.app d).right ≫ A.coalgebraLift (K.obj d) B (e.hom.app d ≫ sq)
        = ((J.obj d).hom ≫ (e.inv.app d).right) ≫
            A.coalgebraLift (K.obj d) B (e.hom.app d ≫ sq) := (Category.assoc _ _ _).symm
      _ = ((e.inv.app d).left ≫ (K.obj d).A.hom) ≫
            A.coalgebraLift (K.obj d) B (e.hom.app d ≫ sq) := congrArg (· ≫ _) w.symm
      _ = (e.inv.app d).left ≫ (K.obj d).A.hom ≫
            A.coalgebraLift (K.obj d) B (e.hom.app d ≫ sq) := Category.assoc _ _ _
      _ = (e.inv.app d).left ≫ (e.hom.app d ≫ sq).left :=
            congrArg ((e.inv.app d).left ≫ ·) (L (K.obj d) (e.hom.app d ≫ sq))
      _ = ((e.inv.app d).left ≫ (e.hom.app d).left) ≫ sq.left := (Category.assoc _ _ _).symm
      _ = 𝟙 _ ≫ sq.left := congrArg (· ≫ _) he
      _ = sq.left := Category.id_comp _
  fac_right d sq := by
    have L : ∀ (c : A.toComonad.Coalgebra) (s : c.A ⟶ B.A),
        A.coalgebraLift c B s ≫ B.A.hom = s.right := by
      intro c s
      have hr : B.a.right = 𝟙 _ :=
        (Category.id_comp _).symm.trans (congrArg Arrow.Hom.right B.unit)
      have hp : B.a.left ≫ B.A.hom = A.fact.p.app B.A :=
        (Arrow.w B.a).trans ((congrArg (_ ≫ ·) hr).trans (Category.comp_id _))
      have hpn : A.fact.Z.map s ≫ A.fact.p.app B.A = A.fact.p.app c.A ≫ s.right :=
        A.fact.p.naturality s
      have hc : c.a.right ≫ A.fact.p.app c.A = 𝟙 _ := congrArg Arrow.Hom.right c.counit
      show (c.a.right ≫ A.fact.Z.map s ≫ B.a.left) ≫ B.A.hom = s.right
      exact (Category.assoc _ _ _).trans <|
        (congrArg (c.a.right ≫ ·) (Category.assoc _ _ _)).trans <|
        (congrArg (fun t : A.fact.Z.obj B.A ⟶ B.A.right ↦ c.a.right ≫ A.fact.Z.map s ≫ t)
          hp).trans <|
        (congrArg (c.a.right ≫ ·) hpn).trans <| (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ s.right) hc).trans (Category.id_comp _)
    have he : (e.inv.app d).right ≫ (e.hom.app d).right = 𝟙 _ :=
      congrArg Arrow.Hom.right (e.inv_hom_id_app d)
    calc ((e.inv.app d).right ≫ A.coalgebraLift (K.obj d) B (e.hom.app d ≫ sq)) ≫ B.A.hom
        = (e.inv.app d).right ≫ A.coalgebraLift (K.obj d) B (e.hom.app d ≫ sq) ≫ B.A.hom :=
          Category.assoc _ _ _
      _ = (e.inv.app d).right ≫ (e.hom.app d ≫ sq).right :=
          congrArg ((e.inv.app d).right ≫ ·) (L (K.obj d) (e.hom.app d ≫ sq))
      _ = ((e.inv.app d).right ≫ (e.hom.app d).right) ≫ sq.right := (Category.assoc _ _ _).symm
      _ = 𝟙 _ ≫ sq.right := congrArg (· ≫ _) he
      _ = sq.right := Category.id_comp _
  naturality {d d'} α sq := by
    have L : ∀ (c c' : A.toComonad.Coalgebra) (φ : c ⟶ c') (s : c'.A ⟶ B.A),
        A.coalgebraLift c B (φ.f ≫ s) = φ.f.right ≫ A.coalgebraLift c' B s := by
      intro c c' φ s
      have hK : c.a.right ≫ A.fact.Z.map φ.f = φ.f.right ≫ c'.a.right :=
        congrArg Arrow.Hom.right φ.h
      show c.a.right ≫ A.fact.Z.map (φ.f ≫ s) ≫ B.a.left =
        φ.f.right ≫ c'.a.right ≫ A.fact.Z.map s ≫ B.a.left
      exact (congrArg (fun t : A.fact.Z.obj c.A ⟶ A.fact.Z.obj B.A ↦ c.a.right ≫ t ≫ B.a.left)
          (A.fact.Z.map_comp φ.f s)).trans <|
        (congrArg (c.a.right ≫ ·) (Category.assoc _ _ _)).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ (A.fact.Z.map s ≫ B.a.left)) hK).trans (Category.assoc _ _ _)
    have h0 : (K.map α).f ≫ e.hom.app d' = e.hom.app d ≫ J.map α := e.hom.naturality α
    have hh : e.hom.app d ≫ J.map α ≫ sq = (K.map α).f ≫ e.hom.app d' ≫ sq :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sq) h0.symm).trans (Category.assoc _ _ _))
    have h1 : J.map α ≫ e.inv.app d' = e.inv.app d ≫ (K.map α).f := e.inv.naturality α
    have hn : (e.inv.app d).right ≫ (K.map α).f.right = (J.map α).right ≫ (e.inv.app d').right :=
      (congrArg Arrow.Hom.right h1).symm
    calc (e.inv.app d).right ≫ A.coalgebraLift (K.obj d) B (e.hom.app d ≫ J.map α ≫ sq)
        = (e.inv.app d).right ≫ A.coalgebraLift (K.obj d) B ((K.map α).f ≫ e.hom.app d' ≫ sq) :=
          congrArg (fun t : (K.obj d).A ⟶ B.A ↦ (e.inv.app d).right ≫
            A.coalgebraLift (K.obj d) B t) hh
      _ = (e.inv.app d).right ≫ (K.map α).f.right ≫
            A.coalgebraLift (K.obj d') B (e.hom.app d' ≫ sq) :=
          congrArg ((e.inv.app d).right ≫ ·) (L _ _ (K.map α) (e.hom.app d' ≫ sq))
      _ = ((e.inv.app d).right ≫ (K.map α).f.right) ≫
            A.coalgebraLift (K.obj d') B (e.hom.app d' ≫ sq) := (Category.assoc _ _ _).symm
      _ = ((J.map α).right ≫ (e.inv.app d').right) ≫
            A.coalgebraLift (K.obj d') B (e.hom.app d' ≫ sq) := congrArg (· ≫ _) hn
      _ = (J.map α).right ≫ (e.inv.app d').right ≫
            A.coalgebraLift (K.obj d') B (e.hom.app d' ≫ sq) := Category.assoc _ _ _

/-- The comparison functor `F-Alg ⥤ J⧄` over `Arrow C` given by a functor `K : D ⥤ C-coalg`
lifting `J`: an `F`-algebra goes to its carrier with the lifts `coalgebraCoherentLifts`.
Original citation: Riehl, Categorical Homotopy Theory, Lemma 12.4.7.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §2.6, (2.27); Barthel, May and Riehl,
Six model structures for DG-modules over DGAs, arXiv:1310.1159, Remark 6.20 (auxiliary; the standard
notion is `GeneratedBy`).
Catalogue: ht-def-cofibrantly-generated-weak-factorization-system-2. -/
def liftComparison {D : Type w} [Category.{w'} D] {J : D ⥤ Arrow C}
    (K : D ⥤ A.toComonad.Coalgebra) (e : K ⋙ A.toComonad.forget ≅ J) :
    A.toMonad.Algebra ⥤ J.CoherentRlpCat where
  obj B := ⟨B.A, A.coalgebraCoherentLifts K e B⟩
  map {B B'} β := ⟨β.f, fun d sq ↦ by
    have L : ∀ (c : A.toComonad.Coalgebra) (s : c.A ⟶ B.A),
        A.coalgebraLift c B' (s ≫ β.f) = A.coalgebraLift c B s ≫ β.f.left := by
      intro c s
      have hβ : A.fact.Z.map β.f ≫ B'.a.left = B.a.left ≫ β.f.left :=
        congrArg Arrow.Hom.left β.h
      show c.a.right ≫ A.fact.Z.map (s ≫ β.f) ≫ B'.a.left =
        (c.a.right ≫ A.fact.Z.map s ≫ B.a.left) ≫ β.f.left
      exact (congrArg (fun t : A.fact.Z.obj c.A ⟶ A.fact.Z.obj B'.A ↦ c.a.right ≫ t ≫ B'.a.left)
          (A.fact.Z.map_comp s β.f)).trans <|
        (congrArg (c.a.right ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (A.fact.Z.map s ≫ ·) hβ).trans (Category.assoc _ _ _).symm))).trans
          (Category.assoc _ _ _).symm
    calc (e.inv.app d).right ≫ A.coalgebraLift (K.obj d) B' (e.hom.app d ≫ sq ≫ β.f)
        = (e.inv.app d).right ≫ A.coalgebraLift (K.obj d) B' ((e.hom.app d ≫ sq) ≫ β.f) :=
          congrArg (fun t : (K.obj d).A ⟶ B'.A ↦ (e.inv.app d).right ≫
            A.coalgebraLift (K.obj d) B' t) (Category.assoc _ _ _).symm
      _ = (e.inv.app d).right ≫ A.coalgebraLift (K.obj d) B (e.hom.app d ≫ sq) ≫ β.f.left :=
          congrArg ((e.inv.app d).right ≫ ·) (L (K.obj d) (e.hom.app d ≫ sq))
      _ = ((e.inv.app d).right ≫ A.coalgebraLift (K.obj d) B (e.hom.app d ≫ sq)) ≫ β.f.left :=
          (Category.assoc _ _ _).symm⟩

/-- The awfs `(C, F)` is *generated by* a category of arrows `J : D ⥤ Arrow C` in the sense of
the two properties of Garner's small object argument (Theorem 12.6.2), without the universality
of the first: a functor `J → C-coalg` over `Arrow C` (`toCoalg`, `toCoalgForget`), and an
equivalence `F-Alg ≌ J⧄` over `Arrow C` whose functor is the comparison `liftComparison` given by
the canonical lifts of the coalgebras `toCoalg d` against `F`-algebras (Lemma 12.4.7). The usual definition
asks an isomorphism of categories; an equivalence is asked here. The tie `functorIsoComparison`
is our reading of the usual 'canonical'. `overArrow` follows from the tie (not proved here) and is kept. Not claimed: the
universality of `toCoalg` among awfs; the enriched case.
Original citation: Riehl, Categorical Homotopy Theory, Theorem 12.6.2.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §2.6, (2.27) and Theorem 2.28; Barthel,
May and Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159, Remark 6.20.
Catalogue: ht-def-cofibrantly-generated-weak-factorization-system-2. -/
structure GeneratedBy {D : Type w} [Category.{w'} D] (J : D ⥤ Arrow C) where
  /-- The equivalence `F-Alg ≌ J⧄`. -/
  equivalence : A.toMonad.Algebra ≌ J.CoherentRlpCat
  /-- The equivalence commutes with the forgetful functors to `Arrow C`. -/
  overArrow : equivalence.functor ⋙ Functor.CoherentRlpCat.forget ≅ A.toMonad.forget
  /-- The functor `J → C-coalg`: a `C`-coalgebra structure on each generator. -/
  toCoalg : D ⥤ A.toComonad.Coalgebra
  /-- `toCoalg` lies over `J`. -/
  toCoalgForget : toCoalg ⋙ A.toComonad.forget ≅ J
  /-- The equivalence is the comparison given by the canonical lifts of `toCoalg`. -/
  functorIsoComparison : equivalence.functor ≅ A.liftComparison toCoalg toCoalgForget

/-- An awfs is *cofibrantly generated* if it is generated (`GeneratedBy`) by a small category of
arrows `J : D ⥤ Arrow C`, with `D : Type v` for `C : Type u` with `Category.{v} C`. Only the
unenriched case is rendered; not claimed: that it is the output of Garner's small object argument.
Original citation: Riehl, Categorical Homotopy Theory, Theorem 12.6.2.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §2.6, (2.27) and Theorem 2.28; Cavallo
and Sattler, The algebraic small object argument as a saturation, arXiv:2506.02759, Definition
3.1.1.
Catalogue: ht-def-cofibrantly-generated-weak-factorization-system-2. -/
def IsCofibrantlyGenerated : Prop :=
  ∃ (D : Type v) (_ : SmallCategory D) (J : D ⥤ Arrow C), Nonempty (A.GeneratedBy J)

end AlgebraicWeakFactorizationSystem

end CategoryTheory
