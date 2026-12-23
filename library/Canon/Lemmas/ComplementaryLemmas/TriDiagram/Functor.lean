import Canon.Lemmas.ComplementaryLemmas.TriDiagram.Squares

/-!
# The functor of a factorization diagram is a functor

A functor out of `[m] ⊛ [n] ⊛ [l]` consists of functors in the directions of `m`, `n` and `l` and of
a 2-morphism for each square in two of these directions, which is the identity on identity squares,
is compatible with pasting in both directions, and satisfies a relation for each cube. A
`TriDiagramFunctor` has all these properties.

* `compL_assoc`, `compL_comp_id`, `compL_id_comp`: the right adjoints form a functor in the
  direction of `l` (in the other directions the functor is a restriction of `Φ`).
* `cellMN_comp_m`, `cellMN_comp_n`, `cellNL_comp_n`, `cellNL_comp_l`, `cellML_comp_m`,
  `cellML_comp_l`: compatibility with pasting.
* `cellMN_id_m`, `cellMN_id_n`, `cellNL_id_n`, `cellNL_id_l`, `cellML_id_m`, `cellML_id_l`: identity
  squares.
* `cube`: the relation of a cube.
-/

universe v u w w' w''

open CategoryTheory Bicategory Limits CoAdmissibleClass

namespace ComplementaryLemmas.TriDiagram

variable {C : Type u} [Category.{v} C] {T : AdmissibleTriple C} {K : CoAdmissibleClass T}
  {S : Type w} [Bicategory.{w', w''} S] {Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S}
  {l m n : ℕ} {c : TriShape l m n ⥤ C}

section

variable (Φ) (hc : K.IsTriDiagram c) {x y z : TriShape l m n}

/-- The value of the functor at a map in the direction of `m`. -/
noncomputable abbrev mapM (a : x ⟶ y) (h : x.1 = y.1 ∧ x.2.2 = y.2.2) :
    Φ.obj ⟨c.obj x⟩ ⟶ Φ.obj ⟨c.obj y⟩ :=
  (Corr.restrictVert Φ).map (T.vert.locHom (c.map a) (hc.vert_mem a h.1 h.2))

/-- The value of the functor at a map in the direction of `n`. -/
noncomputable abbrev mapN (b : x ⟶ y) (h : x.1 = y.1 ∧ x.2.1 = y.2.1) :
    Φ.obj ⟨c.obj y⟩ ⟶ Φ.obj ⟨c.obj x⟩ :=
  (K.starCoAdm Φ).map (K.coAdm.locHomOp (c.map b) (hc.coAdm_mem b h.1 h.2))

/-- The functor and composites in the direction of `m`. -/
noncomputable def compM (a : x ⟶ y) (a' : y ⟶ z) (a'' : x ⟶ z) (h : x.1 = y.1 ∧ x.2.2 = y.2.2)
    (h' : y.1 = z.1 ∧ y.2.2 = z.2.2) :
    mapM Φ hc a'' ⟨h.1.trans h'.1, h.2.trans h'.2⟩ ≅ mapM Φ hc a h ≫ mapM Φ hc a' h' :=
  vertComp Φ (c.map_comp a a').symm _ _ _

/-- The functor and composites in the direction of `n`. -/
noncomputable def compN (b : x ⟶ y) (b' : y ⟶ z) (b'' : x ⟶ z) (h : x.1 = y.1 ∧ x.2.1 = y.2.1)
    (h' : y.1 = z.1 ∧ y.2.1 = z.2.1) :
    mapN Φ hc b'' ⟨h.1.trans h'.1, h.2.trans h'.2⟩ ≅ mapN Φ hc b' h' ≫ mapN Φ hc b h :=
  horizComp Φ (c.map_comp b b').symm _ _ _

/-- The functor and identities in the direction of `m`. -/
noncomputable def idM (a : x ⟶ x) : mapM Φ hc a ⟨rfl, rfl⟩ ≅ 𝟙 _ :=
  vertId Φ (c.map_id x) _

/-- The functor and identities in the direction of `n`. -/
noncomputable def idN (b : x ⟶ x) : mapN Φ hc b ⟨rfl, rfl⟩ ≅ 𝟙 _ :=
  horizId Φ (c.map_id x) _

end

variable {E : K.AdmExtension Φ} {hc : K.IsTriDiagram c} (F : TriDiagramFunctor E c hc)

section

variable {x y z : TriShape l m n}

/-- The functor and composites in the direction of `l`. -/
noncomputable def compL (e : x ⟶ y) (e' : y ⟶ z) (e'' : x ⟶ z) (h : x.2 = y.2) (h' : y.2 = z.2) :
    F.shriek e'' (h.trans h') ≅ F.shriek e' h' ≫ F.shriek e h :=
  conjugateIsoEquiv (F.adj e'' _) ((F.adj e h).comp (F.adj e' h'))
    (vertComp Φ (c.map_comp e e').symm _ _ _).symm

/-- The functor and identities in the direction of `l`. -/
noncomputable def idL (e : x ⟶ x) : F.shriek e rfl ≅ 𝟙 _ :=
  conjugateIsoEquiv (F.adj e rfl) (.id _) (vertId Φ (c.map_id x) _).symm

/-- Composites in the direction of `l` are coherently associative. -/
theorem compL_assoc {t : TriShape l m n} (e₁ : x ⟶ y) (e₂ : y ⟶ z) (e₃ : z ⟶ t) (e₁₂ : x ⟶ z)
    (e₂₃ : y ⟶ t) (e : x ⟶ t) (h₁ : x.2 = y.2) (h₂ : y.2 = z.2) (h₃ : z.2 = t.2) :
    (compL F e₁₂ e₃ e (h₁.trans h₂) h₃).hom ≫ F.shriek e₃ h₃ ◁ (compL F e₁ e₂ e₁₂ h₁ h₂).hom =
      (compL F e₁ e₂₃ e h₁ (h₂.trans h₃)).hom ≫ (compL F e₂ e₃ e₂₃ h₂ h₃).hom ▷ F.shriek e₁ h₁ ≫
        (α_ _ _ _).hom :=
  conjugate_assoc (F.adj e₁ h₁) (F.adj e₂ h₂) (F.adj e₃ h₃) (F.adj e₁₂ _) (F.adj e₂₃ _) (F.adj e _)
    _ _ _ _ ((Corr.restrictVert Φ).mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv _ _ _ _ _ _
      (locHom_comp (c.map_comp e₁ e₂).symm _ _ _) (locHom_comp (c.map_comp e₂ e₃).symm _ _ _)
      (locHom_comp (c.map_comp e₁₂ e₃).symm _ _ _))

/-- Composites with an identity on the right in the direction of `l`. -/
theorem compL_comp_id (e : x ⟶ y) (i : y ⟶ y) (h : x.2 = y.2) :
    (compL F e i e h rfl).hom ≫ (idL F i).hom ▷ F.shriek e h = (λ_ _).inv :=
  conjugate_comp_id (F.adj e h) (F.adj i rfl) _ _
    (mapComp'_comp_id (Corr.restrictVert Φ) (locHom_id (c.map_id y) _)
      (locHom_comp (c.map_comp e i).symm _ _ _))

/-- Composites with an identity on the left in the direction of `l`. -/
theorem compL_id_comp (e : x ⟶ y) (i : x ⟶ x) (h : x.2 = y.2) :
    (compL F i e e rfl h).hom ≫ F.shriek e h ◁ (idL F i).hom = (ρ_ _).inv :=
  conjugate_id_comp (F.adj e h) (F.adj i rfl) _ _
    (mapComp'_id_comp (Corr.restrictVert Φ) (locHom_id (c.map_id x) _)
      (locHom_comp (c.map_comp i e).symm _ _ _))

end

section

variable {x y z x' y' z' : TriShape l m n} (p : x ⟶ y) (q : y ⟶ z) (r : x ⟶ z) (p' : x' ⟶ y')
  (q' : y' ⟶ z') (r' : x' ⟶ z') (s : x ⟶ x') (t : y ⟶ y') (u : z ⟶ z')

/-- The 2-morphisms `cellMN` are compatible with pasting in the direction of `m`. -/
theorem cellMN_comp_m (hp : x.1 = y.1 ∧ x.2.2 = y.2.2) (hq : y.1 = z.1 ∧ y.2.2 = z.2.2)
    (hp' : x'.1 = y'.1 ∧ x'.2.2 = y'.2.2) (hq' : y'.1 = z'.1 ∧ y'.2.2 = z'.2.2)
    (hs : x.1 = x'.1 ∧ x.2.1 = x'.2.1) (ht : y.1 = y'.1 ∧ y.2.1 = y'.2.1)
    (hu : z.1 = z'.1 ∧ z.2.1 = z'.2.1) :
    F.cellMN r s u r' ⟨hp.1.trans hq.1, hp.2.trans hq.2⟩ hs hu
        ⟨hp'.1.trans hq'.1, hp'.2.trans hq'.2⟩ rfl =
      mapN Φ hc s hs ◁ (compM Φ hc p q r hp hq).hom ≫
      leftAdjointSquare.hcomp (F.cellMN p s t p' hp hs ht hp' rfl)
        (F.cellMN q t u q' hq ht hu hq' rfl) ≫
      (compM Φ hc p' q' r' hp' hq').inv ▷ mapN Φ hc u hu :=
  defectCell_vert E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The 2-morphisms `cellMN` are compatible with pasting in the direction of `n`. -/
theorem cellMN_comp_n (hp : x.1 = y.1 ∧ x.2.1 = y.2.1) (hq : y.1 = z.1 ∧ y.2.1 = z.2.1)
    (hp' : x'.1 = y'.1 ∧ x'.2.1 = y'.2.1) (hq' : y'.1 = z'.1 ∧ y'.2.1 = z'.2.1)
    (hs : x.1 = x'.1 ∧ x.2.2 = x'.2.2) (ht : y.1 = y'.1 ∧ y.2.2 = y'.2.2)
    (hu : z.1 = z'.1 ∧ z.2.2 = z'.2.2) :
    F.cellMN s r r' u hs ⟨hp.1.trans hq.1, hp.2.trans hq.2⟩
        ⟨hp'.1.trans hq'.1, hp'.2.trans hq'.2⟩ hu rfl =
      (compN Φ hc p q r hp hq).hom ▷ mapM Φ hc s hs ≫
      leftAdjointSquare.vcomp (F.cellMN t q q' u ht hq hq' hu rfl)
        (F.cellMN s p p' t hs hp hp' ht rfl) ≫
      mapM Φ hc u hu ◁ (compN Φ hc p' q' r' hp' hq').inv :=
  defectCell_horiz E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The 2-morphisms `cellNL` are compatible with pasting in the direction of `n`. -/
theorem cellNL_comp_n (hp : x.1 = y.1 ∧ x.2.1 = y.2.1) (hq : y.1 = z.1 ∧ y.2.1 = z.2.1)
    (hp' : x'.1 = y'.1 ∧ x'.2.1 = y'.2.1) (hq' : y'.1 = z'.1 ∧ y'.2.1 = z'.2.1)
    (hs : x.2 = x'.2) (ht : y.2 = y'.2) (hu : z.2 = z'.2) :
    F.cellNL r s u r' ⟨hp.1.trans hq.1, hp.2.trans hq.2⟩ hs hu
        ⟨hp'.1.trans hq'.1, hp'.2.trans hq'.2⟩ rfl =
      F.shriek u hu ◁ (compN Φ hc p q r hp hq).hom ≫
      rightAdjointSquare.vcomp (F.cellNL q t u q' hq ht hu hq' rfl)
        (F.cellNL p s t p' hp hs ht hp' rfl) ≫
      (compN Φ hc p' q' r' hp' hq').inv ▷ F.shriek s hs :=
  (congrArg (mateEquiv (F.adj u hu) (F.adj s hs))
    (defectCell_horiz E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).trans
      (mateEquiv_vpaste (F.adj u hu) (F.adj t ht) (F.adj s hs) _ _ _ _)

/-- The 2-morphisms `cellNL` are compatible with pasting in the direction of `l`. -/
theorem cellNL_comp_l (hp : x.2 = y.2) (hq : y.2 = z.2) (hp' : x'.2 = y'.2) (hq' : y'.2 = z'.2)
    (hs : x.1 = x'.1 ∧ x.2.1 = x'.2.1) (ht : y.1 = y'.1 ∧ y.2.1 = y'.2.1)
    (hu : z.1 = z'.1 ∧ z.2.1 = z'.2.1) :
    F.cellNL s r r' u hs (hp.trans hq) (hp'.trans hq') hu rfl =
      (compL F p' q' r' hp' hq').hom ▷ mapN Φ hc s hs ≫
      rightAdjointSquare.hcomp (F.cellNL s p p' t hs hp hp' ht rfl)
        (F.cellNL t q q' u ht hq hq' hu rfl) ≫
      mapN Φ hc u hu ◁ (compL F p q r hp hq).inv :=
  (congrArg (mateEquiv (F.adj r' (hp'.trans hq')) (F.adj r (hp.trans hq)))
    (defectCell_vert E _ _ _ (c.map_comp p' q').symm (c.map_comp p q).symm _ _ _ _ _ _ _ _ _ _ _
      _)).trans
      (mateEquiv_hpaste (F.adj p' hp') (F.adj p hp) (F.adj q' hq') (F.adj q hq)
        (F.adj r' (hp'.trans hq')) (F.adj r (hp.trans hq)) _ _ _ _)

/-- The 2-morphisms `cellML` are compatible with pasting in the direction of `m`. -/
theorem cellML_comp_m (hp : x.1 = y.1 ∧ x.2.2 = y.2.2) (hq : y.1 = z.1 ∧ y.2.2 = z.2.2)
    (hp' : x'.1 = y'.1 ∧ x'.2.2 = y'.2.2) (hq' : y'.1 = z'.1 ∧ y'.2.2 = z'.2.2)
    (hs : x.2 = x'.2) (ht : y.2 = y'.2) (hu : z.2 = z'.2) :
    F.cellML r s u r' ⟨hp.1.trans hq.1, hp.2.trans hq.2⟩ hs hu
        ⟨hp'.1.trans hq'.1, hp'.2.trans hq'.2⟩ rfl =
      F.shriek s hs ◁ (compM Φ hc p q r hp hq).hom ≫
      rightAdjointSquare.vcomp (F.cellML p s t p' hp hs ht hp' rfl)
        (F.cellML q t u q' hq ht hu hq' rfl) ≫
      (compM Φ hc p' q' r' hp' hq').inv ▷ F.shriek u hu :=
  (congrArg (mateEquiv (F.adj s hs) (F.adj u hu))
    (isoMapOfCommSq_horiz (Corr.restrictVert Φ) _ _ _ (locHom_comp (c.map_comp p q).symm _ _ _)
      (locHom_comp (c.map_comp p' q').symm _ _ _))).trans
      (mateEquiv_vpaste (F.adj s hs) (F.adj t ht) (F.adj u hu) _ _ _ _)

/-- The 2-morphisms `cellML` are compatible with pasting in the direction of `l`. -/
theorem cellML_comp_l (hp : x.2 = y.2) (hq : y.2 = z.2) (hp' : x'.2 = y'.2) (hq' : y'.2 = z'.2)
    (hs : x.1 = x'.1 ∧ x.2.2 = x'.2.2) (ht : y.1 = y'.1 ∧ y.2.2 = y'.2.2)
    (hu : z.1 = z'.1 ∧ z.2.2 = z'.2.2) :
    F.cellML s r r' u hs (hp.trans hq) (hp'.trans hq') hu rfl =
      (compL F p q r hp hq).hom ▷ mapM Φ hc s hs ≫
      rightAdjointSquare.hcomp (F.cellML s p p' t hs hp hp' ht rfl)
        (F.cellML t q q' u ht hq hq' hu rfl) ≫
      mapM Φ hc u hu ◁ (compL F p' q' r' hp' hq').inv :=
  (congrArg (mateEquiv (F.adj r (hp.trans hq)) (F.adj r' (hp'.trans hq')))
    (isoMapOfCommSq_vert (Corr.restrictVert Φ) _ _ _ (locHom_comp (c.map_comp p q).symm _ _ _)
      (locHom_comp (c.map_comp p' q').symm _ _ _))).trans
      (mateEquiv_hpaste (F.adj p hp) (F.adj p' hp') (F.adj q hq) (F.adj q' hq')
        (F.adj r (hp.trans hq)) (F.adj r' (hp'.trans hq')) _ _ _ _)

end

section

variable {x y : TriShape l m n} (p : x ⟶ y) (q : x ⟶ x) (r : y ⟶ y)

/-- The 2-morphism `cellMN` of a square with identities in the direction of `m`. -/
theorem cellMN_id_m (hp : x.1 = y.1 ∧ x.2.1 = y.2.1) :
    F.cellMN q p p r ⟨rfl, rfl⟩ hp hp ⟨rfl, rfl⟩ rfl =
      mapN Φ hc p hp ◁ (idM Φ hc q).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (idM Φ hc r).inv ▷ mapN Φ hc p hp :=
  defectCell_id_vert E _ _ _ _ _ _ _

/-- The 2-morphism `cellMN` of a square with identities in the direction of `n`. -/
theorem cellMN_id_n (hp : x.1 = y.1 ∧ x.2.2 = y.2.2) :
    F.cellMN p q r p hp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hp rfl =
      (idN Φ hc q).hom ▷ mapM Φ hc p hp ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫
        mapM Φ hc p hp ◁ (idN Φ hc r).inv :=
  defectCell_id_horiz E _ _ _ _ _ _ _

/-- The 2-morphism `cellNL` of a square with identities in the direction of `n`. -/
theorem cellNL_id_n (hp : x.2 = y.2) :
    F.cellNL q p p r ⟨rfl, rfl⟩ hp hp ⟨rfl, rfl⟩ rfl =
      F.shriek p hp ◁ (idN Φ hc q).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (idN Φ hc r).inv ▷ F.shriek p hp :=
  (congrArg (mateEquiv (F.adj p hp) (F.adj p hp)) (defectCell_id_horiz E _ _ _ _ _ _ _)).trans
    (mateEquiv_vid (F.adj p hp) _ _)

/-- The 2-morphism `cellNL` of a square with identities in the direction of `l`. -/
theorem cellNL_id_l (hp : x.1 = y.1 ∧ x.2.1 = y.2.1) :
    F.cellNL p q r p hp rfl rfl hp rfl =
      (idL F r).hom ▷ mapN Φ hc p hp ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ mapN Φ hc p hp ◁ (idL F q).inv :=
  (congrArg (mateEquiv (F.adj r rfl) (F.adj q rfl))
    (defectCell_id_vert E _ (c.map_id y) (c.map_id x) _ _ _ _)).trans
    (mateEquiv_hid (F.adj r rfl) (F.adj q rfl) _ _)

/-- The 2-morphism `cellML` of a square with identities in the direction of `m`. -/
theorem cellML_id_m (hp : x.2 = y.2) :
    F.cellML q p p r ⟨rfl, rfl⟩ hp hp ⟨rfl, rfl⟩ rfl =
      F.shriek p hp ◁ (idM Φ hc q).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (idM Φ hc r).inv ▷ F.shriek p hp :=
  (congrArg (mateEquiv (F.adj p hp) (F.adj p hp))
    (isoMapOfCommSq_id_horiz (Corr.restrictVert Φ) _ (locHom_id (c.map_id x) _)
      (locHom_id (c.map_id y) _))).trans (mateEquiv_vid (F.adj p hp) _ _)

/-- The 2-morphism `cellML` of a square with identities in the direction of `l`. -/
theorem cellML_id_l (hp : x.1 = y.1 ∧ x.2.2 = y.2.2) :
    F.cellML p q r p hp rfl rfl hp rfl =
      (idL F q).hom ▷ mapM Φ hc p hp ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ mapM Φ hc p hp ◁ (idL F r).inv :=
  (congrArg (mateEquiv (F.adj q rfl) (F.adj r rfl))
    (isoMapOfCommSq_id_vert (Corr.restrictVert Φ) _ (locHom_id (c.map_id x) _)
      (locHom_id (c.map_id y) _))).trans
      (mateEquiv_hid (F.adj q rfl) (F.adj r rfl) _ _)

end

/-- The cube relation: both ways around a cube from `Φ ∘ Φ* ∘ Φ!` to `Φ! ∘ Φ* ∘ Φ` agree. The maps
`a` go in the direction of `m`, the maps `b` in that of `n` and the maps `e` in that of `l`. -/
theorem cube {x₀₀₀ x₁₀₀ x₀₁₀ x₁₁₀ x₀₀₁ x₁₀₁ x₀₁₁ x₁₁₁ : TriShape l m n}
    (a₀₀ : x₀₀₀ ⟶ x₁₀₀) (a₁₀ : x₀₁₀ ⟶ x₁₁₀) (a₀₁ : x₀₀₁ ⟶ x₁₀₁) (a₁₁ : x₀₁₁ ⟶ x₁₁₁)
    (b₀₀ : x₀₀₀ ⟶ x₀₁₀) (b₁₀ : x₁₀₀ ⟶ x₁₁₀) (b₀₁ : x₀₀₁ ⟶ x₀₁₁) (b₁₁ : x₁₀₁ ⟶ x₁₁₁)
    (e₀₀ : x₀₀₀ ⟶ x₀₀₁) (e₁₀ : x₁₀₀ ⟶ x₁₀₁) (e₀₁ : x₀₁₀ ⟶ x₀₁₁) (e₁₁ : x₁₁₀ ⟶ x₁₁₁)
    (ha₀₀ ha₁₀ ha₀₁ ha₁₁ hb₀₀ hb₁₀ hb₀₁ hb₁₁ he₀₀ he₁₀ he₀₁ he₁₁) :
    F.shriek e₀₁ he₀₁ ◁ F.cellMN a₀₀ b₀₀ b₁₀ a₁₀ ha₀₀ hb₀₀ hb₁₀ ha₁₀ rfl ≫
        rightAdjointSquare.vcomp (F.cellML a₁₀ e₀₁ e₁₁ a₁₁ ha₁₀ he₀₁ he₁₁ ha₁₁ rfl)
          (F.cellNL b₁₀ e₁₀ e₁₁ b₁₁ hb₁₀ he₁₀ he₁₁ hb₁₁ rfl) =
      rightAdjointSquare.vcomp (F.cellNL b₀₀ e₀₀ e₀₁ b₀₁ hb₀₀ he₀₀ he₀₁ hb₀₁ rfl)
          (F.cellML a₀₀ e₀₀ e₁₀ a₀₁ ha₀₀ he₀₀ he₁₀ ha₀₁ rfl) ≫
        F.cellMN a₀₁ b₀₁ b₁₁ a₁₁ ha₀₁ hb₀₁ hb₁₁ ha₁₁ rfl ▷ F.shriek e₁₀ he₁₀ := by
  have w {x y z t : TriShape l m n} (a : x ⟶ y) (b : x ⟶ z) (b' : y ⟶ t) (a' : z ⟶ t) :
      c.map a ≫ c.map b' = c.map b ≫ c.map a' := by
    rw [← c.map_comp, ← c.map_comp]
    rfl
  exact cube_mate (F.adj e₀₁ he₀₁) (F.adj e₀₀ he₀₀) (F.adj e₁₁ he₁₁) (F.adj e₁₀ he₁₀)
    (defectCell_cube E (w a₀₀ e₀₀ e₁₀ a₀₁) (w a₁₀ e₀₁ e₁₁ a₁₁) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hc.defect_mn b₀₀ a₀₀ a₁₀ b₁₀ hb₀₀ ha₀₀ ha₁₀ hb₁₀ rfl)
      (hc.defect_mn b₀₁ a₀₁ a₁₁ b₁₁ hb₀₁ ha₀₁ ha₁₁ hb₁₁ rfl)
      (hc.defect_nl b₀₀ e₀₀ e₀₁ b₀₁ hb₀₀ he₀₀ he₀₁ hb₀₁ rfl)
      (hc.defect_nl b₁₀ e₁₀ e₁₁ b₁₁ hb₁₀ he₁₀ he₁₁ hb₁₁ rfl))

end ComplementaryLemmas.TriDiagram
