import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ProductInvariance
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.TwoPointSpace
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Two homotopic maps of animated algebras

The constant functor at a contractible space with two points is an animated algebra over every
ring, a model of the zero ring.  Its two points are homotopic maps from the constant functor at the
point, and they differ.

## Main results

* `DerivedGeometry.exists_homotopic_ne`: two maps of animated algebras that are homotopic and not
  equal.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityCat

noncomputable section

namespace DerivedGeometry

section

variable {C : Type} [Category.{u} C]

/-- The constant functors to spaces. -/
def constantSpaces (C : Type) [Category.{u} C] : SSet.infinityCategoryOfSpaces.{u} ⟶
    (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u} :=
  curry (snd (opIndex C) SSet.infinityCategoryOfSpaces.{u})

theorem homOfVertex_constantSpaces (v : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌) :
    SSet.homOfVertex ((constantSpaces C).app _ v) = SSet.const v := by
  rw [constantSpaces, homOfVertex_curry_app, lift_snd]

theorem constantSpaces_evalAt (a : C) :
    constantSpaces C ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a) = 𝟙 _ := by
  rw [comp_evalAt, constantSpaces, uncurry_curry, lift_snd]

/-- The values of the constant functor at the point are points. -/
theorem nonempty_isTerminal_spaceAt_pt (a : C) : Nonempty (Limits.IsTerminal
    (spaceAt (SSet.homOfVertex ((constantSpaces C).app _ SSet.pt.{u})) a)) := by
  have h : (SSet.const SSet.pt.{u} : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}).app _
      (opVertex a) = SSet.pt.{u} := by simp
  rw [homOfVertex_constantSpaces, spaceAt, h]
  exact ⟨stdSimplex.isTerminalObj₀⟩

variable {v : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}

/-- The constant functor at a final space is equivalent to the one at the point. -/
theorem exists_invStruct_constantSpaces (hv : IsHomTerminal SSet.infinityCategoryOfSpaces.{u} v) :
    ∃ e : Edge ((constantSpaces C).app _ SSet.pt.{u}) ((constantSpaces C).app _ v),
      Nonempty e.InvStruct := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have hp := (isStronglyFinal_iff_isHomTerminal _).2 isHomTerminal_pt.{u}
  have hv := (isStronglyFinal_iff_isHomTerminal _).2 hv
  obtain ⟨e⟩ := hv.nonempty_edge SSet.pt.{u}
  obtain ⟨g⟩ := hp.nonempty_edge v
  obtain ⟨a⟩ := hp.nonempty_compStruct e g (Edge.id _)
  obtain ⟨b⟩ := hv.nonempty_compStruct g e (Edge.id _)
  exact ⟨e.map (constantSpaces C), ⟨Edge.InvStruct.map ⟨g, a, b⟩ (constantSpaces C)⟩⟩

/-- The constant functor at a final space takes every object to a point. -/
theorem takesToPoint_constantSpaces (hv : IsHomTerminal SSet.infinityCategoryOfSpaces.{u} v)
    (a : C) : TakesToPoint (SSet.homOfVertex ((constantSpaces C).app _ v)) a := by
  obtain ⟨e, ⟨I⟩⟩ := exists_invStruct_constantSpaces (C := C) hv
  refine takesToPoint_of_invertible e I ?_
  obtain ⟨h⟩ := nonempty_isTerminal_spaceAt_pt a
  have : IsIso (toUnit (spaceAt (SSet.homOfVertex ((constantSpaces C).app _ SSet.pt.{u})) a)) :=
    Limits.isIso_of_isTerminal h isTerminalTensorUnit _
  exact isHomotopyEquivalence_of_isIso _

/-- The constant functor at a final space takes any two maps to a product. -/
theorem takesToProduct_constantSpaces (hv : IsHomTerminal SSet.infinityCategoryOfSpaces.{u} v)
    {a b c : C} (i : a ⟶ c) (j : b ⟶ c) :
    TakesToProduct (SSet.homOfVertex ((constantSpaces C).app _ v)) i j := by
  obtain ⟨e, ⟨I⟩⟩ := exists_invStruct_constantSpaces (C := C) hv
  refine takesToProduct_of_invertible e I ?_
  obtain ⟨ha⟩ := nonempty_isTerminal_spaceAt_pt a
  obtain ⟨hb⟩ := nonempty_isTerminal_spaceAt_pt b
  obtain ⟨hc⟩ := nonempty_isTerminal_spaceAt_pt c
  let p : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u} :=
    SSet.homOfVertex ((constantSpaces C).app _ SSet.pt.{u})
  have : IsIso (lift (spaceMap p i) (spaceMap p j)) :=
    Limits.isIso_of_isTerminal hc (Limits.IsTerminal.ofUniqueHom
      (fun Z => lift (ha.from Z) (hb.from Z))
      fun Z m => CartesianMonoidalCategory.hom_ext _ _ (ha.hom_ext _ _) (hb.hom_ext _ _)) _
  exact isHomotopyEquivalence_of_isIso _

end

/-- **Two homotopic maps of animated algebras that differ.**  There is a triangle with an identity
as its last edge whose other two edges are not equal. -/
theorem exists_homotopic_ne (k : Type u) [CommRing k] : ∃ s : (animatedAlgebras k) _⦋2⦌,
    (animatedAlgebras k).δ 0 s =
        (animatedAlgebras k).σ 0 ((animatedAlgebras k).δ 0 ((animatedAlgebras k).δ 2 s)) ∧
      (animatedAlgebras k).δ 1 s ≠ (animatedAlgebras k).δ 2 s := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  let S := SSet.infinityCategoryOfSpaces.{u}
  -- the two points of the space with two points
  let i (b : Bool) : ptK.{u} ⟶ TwoPointSpace.kan.{u} :=
    ObjectProperty.homMk (codisc.ofVertices _ fun _ => ⟨b⟩)
  let e (b : Bool) : S _⦋1⦌ :=
    (CoherentNerve.ofNerve SSet.Kan.{u}).app _ (ComposableArrows.mk₁ (i b))
  have he : e false ≠ e true := fun h => by
    obtain ⟨h₀, h₁, h'⟩ :=
      (mk₁_eq_mk₁_iff _ _).1 (CoherentNerve.ofNerve_app_injective SSet.Kan.{u} _ h)
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h'
    have h'' := congrArg (fun f => (f.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) 0).down) h'
    exact Bool.noConfusion h''
  have hδ : ∀ (j : Fin 2), S.δ j (e false) = S.δ j (e true) := fun j => by
    refine (δ_naturality_apply (CoherentNerve.ofNerve SSet.Kan.{u}) j _).symm.trans
      (Eq.trans (congrArg _ ?_) (δ_naturality_apply (CoherentNerve.ofNerve SSet.Kan.{u}) j _))
    fin_cases j <;> exact ComposableArrows.ext₀ rfl
  have hx : IsHomTerminal S (S.δ 1 (e true)) :=
    (congrArg (IsHomTerminal S) (vertex_ext _ SSet.pt.{u} rfl)).mpr isHomTerminal_pt
  have hy : IsHomTerminal S (S.δ 0 (e true)) := TwoPointSpace.isHomTerminal_space
  obtain ⟨t⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 hy).nonempty_compStruct
    (Edge.mk' (e true)) (Edge.id _) (Edge.mk (e false) (hδ 1) (hδ 0))
  -- constant functors at final spaces
  let F : S.Subcomplex := InfinityCat.fullSubcomplex S {v | IsHomTerminal S v}
  let c : (F : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    SSet.Subcomplex.lift (F.ι ≫ constantSpaces (PolynomialAlgebraCat k))
      (range_le_fullSubcomplex _ fun y =>
        have hv : IsHomTerminal S y.1 := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.2
        ⟨takesToPoint_constantSpaces hv _, fun P Q => takesToProduct_constantSpaces hv _ _⟩)
  have ht : t.simplex ∈ F.obj (op ⦋2⦌) := by
    refine CoherentNerve.mem_fullSubcomplex_of_δ_two_of_δ_zero _ _ ?_ ?_
    · rw [t.d₂]
      exact mem_fullSubcomplex_of_edge _ hx hy
    · rw [t.d₀]
      exact mem_fullSubcomplex_of_edge _ hy hy
  obtain ⟨T, hT⟩ : ∃ T : (F : SSet.{u + 1}) _⦋2⦌, T.1 = t.simplex := ⟨⟨_, ht⟩, rfl⟩
  refine ⟨c.app _ T, ?_, fun h => he ?_⟩
  · rw [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply, ← σ_naturality_apply]
    refine congrArg (c.app _) (Subtype.ext ?_)
    refine (congrArg (S.δ 0) hT).trans (t.d₀.trans ((Edge.id_edge _).trans (congrArg (S.σ 0) ?_)))
    exact congrArg (S.δ 0) (t.d₂.symm.trans (congrArg (S.δ 2) hT.symm))
  · rw [← δ_naturality_apply, ← δ_naturality_apply] at h
    have hval : ∀ x : (F : SSet.{u + 1}) _⦋1⦌, (SSet.evalAt S (opVertex ⟨0⟩)).app _
        (c.app _ x).1 = x.1 := fun x =>
      congrArg (fun φ => φ.app _ x.1) (constantSpaces_evalAt (⟨0⟩ : PolynomialAlgebraCat k))
    have h₁ : ((F : SSet.{u + 1}).δ 1 T).1 = e false := (congrArg (S.δ 1) hT).trans t.d₁
    have h₂ : ((F : SSet.{u + 1}).δ 2 T).1 = e true := (congrArg (S.δ 2) hT).trans t.d₂
    rw [← h₁, ← h₂, ← hval, ← hval, h]

end DerivedGeometry
