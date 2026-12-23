import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentNatZero

/-!
# Function complexes into spaces of homotopy coherent natural transformations

Maps from a simplicial set `S` to the homotopy coherent natural transformations from `P` to `G` are
the homotopy coherent natural transformations from `P` to the diagram of the function complexes
`G(d)^S`.

## Main results

* `ComplementaryLemmas.functionComplexIso`: the isomorphism.
* `ComplementaryLemmas.map_unit_functionComplexIso`: it respects coaugmentations of cobar constructions.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  HigherCat

universe u

namespace ComplementaryLemmas

variable {D : Type} [SmallCategory D] {P G : D ⥤ SSet.{u}} {K L S : SSet.{u}}

/-- Maps to the homotopy coherent natural transformations are coherent families. -/
def coherentHomEquiv (P G : D ⥤ SSet.{u}) (K : SSet.{u}) :
    (K ⟶ coherentNat P G) ≃ {φ : CoherentFamily P G K // φ.IsCoherent} where
  toFun f := ⟨(coherentNat.universal P G).comap f, (coherentNat.universal_isCoherent P G).comap f⟩
  invFun φ := coherentNat.ofFamily φ.1 φ.2
  left_inv f := (coherentNat.comp_ofFamily f _ (coherentNat.universal_isCoherent P G)).symm.trans
    ((congrArg (f ≫ ·) (coherentNat.ofFamily_universal P G)).trans (Category.comp_id f))
  right_inv φ := by
    refine Subtype.ext (funext fun n => funext fun σ => ?_)
    ext q ⟨a, t, k⟩
    exact congrArg (fun x => (φ.1 n σ).app q (a, t, x))
      ((SSet.yonedaEquiv_symm_app_objEquiv_symm k (𝟙 q.unop)).trans (Functor.map_id_apply K q k))

/-- Moving the first factor of a product to the third place. -/
def shuffle (A B C E : SSet.{u}) : A ⊗ B ⊗ C ⊗ E ≅ B ⊗ C ⊗ A ⊗ E where
  hom := lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _ ≫ fst _ _)
    (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)))
  inv := lift (snd _ _ ≫ snd _ _ ≫ fst _ _) (lift (fst _ _) (lift (snd _ _ ≫ fst _ _)
    (snd _ _ ≫ snd _ _ ≫ snd _ _)))

/-- Moving a factor of the parameter object to the values of a family. -/
def familyCurry (S : SSet.{u}) : CoherentFamily P G (S ⊗ K) ≃ CoherentFamily P (G ⋙ ihom S) K where
  toFun φ n σ := curry ((shuffle S _ _ K).hom ≫ φ n σ)
  invFun ψ n σ := (shuffle S _ _ K).inv ≫ uncurry (ψ n σ)
  left_inv φ := by
    funext n σ
    exact (congrArg ((shuffle S _ _ K).inv ≫ ·) (uncurry_curry _)).trans (Iso.inv_hom_id_assoc _ _)
  right_inv ψ := by
    funext n σ
    exact (congrArg curry (Iso.hom_inv_id_assoc _ _)).trans (curry_uncurry _)

theorem comp_curry_shuffle_comp {A A' B X Y : SSet.{u}} (a : A ⟶ A') (ψ : A' ⊗ B ⊗ S ⊗ K ⟶ X)
    (c : X ⟶ Y) : a ▷ (B ⊗ K) ≫ curry ((shuffle S A' B K).hom ≫ ψ) ≫ (ihom S).map c =
      curry ((shuffle S A B K).hom ≫ a ▷ (B ⊗ S ⊗ K) ≫ ψ ≫ c) := by
  rw [← curry_natural_right, ← curry_natural_left, Category.assoc]
  rfl

theorem comp_curry_shuffle {A B B' X : SSet.{u}} (b : B ⟶ B') (ψ : A ⊗ B' ⊗ S ⊗ K ⟶ X) :
    A ◁ (b ▷ K) ≫ curry ((shuffle S A B' K).hom ≫ ψ) =
      curry ((shuffle S A B K).hom ≫ A ◁ (b ▷ (S ⊗ K)) ≫ ψ) := by
  rw [← curry_natural_left]
  rfl

theorem isCoherent_familyCurry_iff (φ : CoherentFamily P G (S ⊗ K)) :
    (familyCurry S φ).IsCoherent ↔ φ.IsCoherent := by
  refine forall_congr' fun k => forall_congr' fun n => forall_congr' fun θ =>
    forall_congr' fun σ => ?_
  have h₁ := comp_curry_shuffle_comp (S := S) (K := K)
    (P.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))) (φ k ((nerve D).map θ.op σ))
    (G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))))
  refine (Eq.congr h₁ (comp_curry_shuffle (SSet.stdSimplex.map θ) (φ n σ))).trans ?_
  exact curry_injective.eq_iff.trans (cancel_epi _)

theorem familyCurry_comap (φ : CoherentFamily P G (S ⊗ K)) (f : L ⟶ K) :
    familyCurry S (φ.comap (S ◁ f)) = (familyCurry S φ).comap f := by
  funext n σ
  exact curry_natural_left (P.obj σ.left ◁ (Δ[n] ◁ f)) ((shuffle S _ _ K).hom ≫ φ n σ)

/-- Maps to a function complex into the homotopy coherent natural transformations from `P` to `G`
are maps to the homotopy coherent natural transformations into the function complexes of `G`. -/
noncomputable def functionComplexEquiv (P G : D ⥤ SSet.{u}) (S K : SSet.{u}) :
    (K ⟶ (ihom S).obj (coherentNat P G)) ≃ (K ⟶ coherentNat P (G ⋙ ihom S)) :=
  ((ihom.adjunction S).homEquiv K _).symm.trans <| (coherentHomEquiv P G (S ⊗ K)).trans <|
    ((familyCurry S).subtypeEquiv fun φ => (isCoherent_familyCurry_iff φ).symm).trans
      (coherentHomEquiv P (G ⋙ ihom S) K).symm

theorem comap_functionComplexEquiv (f : K ⟶ (ihom S).obj (coherentNat P G)) :
    (coherentNat.universal P (G ⋙ ihom S)).comap (functionComplexEquiv P G S K f) =
      familyCurry S ((coherentNat.universal P G).comap (uncurry f)) :=
  congrArg Subtype.val ((coherentHomEquiv P (G ⋙ ihom S) K).apply_symm_apply _)

theorem functionComplexEquiv_comp (g : L ⟶ K) (f : K ⟶ (ihom S).obj (coherentNat P G)) :
    functionComplexEquiv P G S L (g ≫ f) = g ≫ functionComplexEquiv P G S K f := by
  refine coherentNat.hom_ext_universal ?_
  rw [CoherentFamily.comap_comp, comap_functionComplexEquiv, comap_functionComplexEquiv,
    uncurry_natural_left, CoherentFamily.comap_comp, familyCurry_comap]

/-- The isomorphism from the function complex of `S` and of the homotopy coherent natural
transformations to those into the function complexes of `S` and of the values. -/
noncomputable def functionComplexIso (P G : D ⥤ SSet.{u}) (S : SSet.{u}) :
    (ihom S).obj (coherentNat P G) ≅ coherentNat P (G ⋙ ihom S) where
  hom := functionComplexEquiv P G S _ (𝟙 _)
  inv := (functionComplexEquiv P G S _).symm (𝟙 _)
  hom_inv_id := (functionComplexEquiv P G S _).injective <| by
    rw [functionComplexEquiv_comp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← functionComplexEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]

theorem comap_comp_functionComplexIso (f : K ⟶ (ihom S).obj (coherentNat P G)) :
    (coherentNat.universal P (G ⋙ ihom S)).comap (f ≫ (functionComplexIso P G S).hom) =
      familyCurry S ((coherentNat.universal P G).comap (uncurry f)) := by
  rw [← comap_functionComplexEquiv]
  exact congrArg (fun t => (coherentNat.universal P (G ⋙ ihom S)).comap t)
    ((functionComplexEquiv_comp f (𝟙 _)).symm.trans (congrArg _ (Category.comp_id f)))

theorem familyCurry_postcomp {G' : D ⥤ SSet.{u}} (φ : CoherentFamily P G (S ⊗ K)) (β : G ⟶ G') :
    familyCurry S (φ.postcomp β) =
      (familyCurry S φ).postcomp (Functor.whiskerRight β (ihom S)) := by
  funext n σ
  exact (congrArg curry (Category.assoc _ _ _).symm).trans
    (curry_natural_right ((shuffle S _ _ K).hom ≫ φ n σ) (β.app σ.right))

theorem familyCurry_precomp {P' : D ⥤ SSet.{u}} (φ : CoherentFamily P G (S ⊗ K)) (α : P' ⟶ P) :
    familyCurry S (φ.precomp α) = (familyCurry S φ).precomp α := by
  funext n σ
  exact curry_natural_left (α.app σ.left ▷ (Δ[n] ⊗ K)) ((shuffle S _ _ K).hom ≫ φ n σ)

theorem familyCurry_pre {T : SSet.{u}} (φ : CoherentFamily P G (S ⊗ K)) (g : T ⟶ S) :
    familyCurry T (φ.comap (g ▷ K)) =
      (familyCurry S φ).postcomp (Functor.whiskerLeft G (pre g)) := by
  funext n σ
  exact (curry_pre_app g ((shuffle S _ _ K).hom ≫ φ n σ)).symm

theorem comap_universal_postcomp {G' : D ⥤ SSet.{u}} (f : K ⟶ coherentNat P G) (β : G ⟶ G') :
    (coherentNat.universal P G').comap (f ≫ coherentNat.postcomp P β) =
      ((coherentNat.universal P G).comap f).postcomp β := by
  rw [CoherentFamily.comap_comp, CoherentFamily.postcomp_comap]
  rfl

theorem comap_universal_precomp {P' : D ⥤ SSet.{u}} (f : K ⟶ coherentNat P G) (α : P' ⟶ P) :
    (coherentNat.universal P' G).comap (f ≫ coherentNat.precomp α G) =
      ((coherentNat.universal P G).comap f).precomp α := by
  rw [CoherentFamily.comap_comp, CoherentFamily.precomp_comap]
  rfl

theorem functionComplexIso_hom_postcomp {G' : D ⥤ SSet.{u}} (β : G ⟶ G') :
    (ihom S).map (coherentNat.postcomp P β) ≫ (functionComplexIso P G' S).hom =
      (functionComplexIso P G S).hom ≫
        coherentNat.postcomp P (Functor.whiskerRight β (ihom S)) := by
  have h (f : (ihom S).obj (coherentNat P G) ⟶ (ihom S).obj (coherentNat P G)) :
      (f ≫ (ihom S).map (coherentNat.postcomp P β)) ≫ (functionComplexIso P G' S).hom =
        (f ≫ (functionComplexIso P G S).hom) ≫
          coherentNat.postcomp P (Functor.whiskerRight β (ihom S)) := by
    refine coherentNat.hom_ext_universal ?_
    rw [comap_comp_functionComplexIso, uncurry_natural_right, comap_universal_postcomp,
      comap_universal_postcomp, familyCurry_postcomp, comap_comp_functionComplexIso]
  simpa only [Category.id_comp] using h (𝟙 _)

theorem functionComplexIso_hom_precomp {P' : D ⥤ SSet.{u}} (α : P' ⟶ P) :
    (ihom S).map (coherentNat.precomp α G) ≫ (functionComplexIso P' G S).hom =
      (functionComplexIso P G S).hom ≫ coherentNat.precomp α (G ⋙ ihom S) := by
  have h (f : (ihom S).obj (coherentNat P G) ⟶ (ihom S).obj (coherentNat P G)) :
      (f ≫ (ihom S).map (coherentNat.precomp α G)) ≫ (functionComplexIso P' G S).hom =
        (f ≫ (functionComplexIso P G S).hom) ≫ coherentNat.precomp α (G ⋙ ihom S) := by
    refine coherentNat.hom_ext_universal ?_
    rw [comap_comp_functionComplexIso, uncurry_natural_right, comap_universal_precomp,
      comap_universal_precomp, familyCurry_precomp, comap_comp_functionComplexIso]
  simpa only [Category.id_comp] using h (𝟙 _)

theorem uncurry_comp_pre {T X : SSet.{u}} (g : T ⟶ S) (f : K ⟶ (ihom S).obj X) :
    uncurry (f ≫ (pre g).app X) = g ▷ K ≫ uncurry f := by
  have h := congrArg uncurry (curry_pre_app g (uncurry f))
  rwa [curry_uncurry, uncurry_curry] at h

theorem functionComplexIso_hom_pre {T : SSet.{u}} (g : T ⟶ S) :
    (pre g).app (coherentNat P G) ≫ (functionComplexIso P G T).hom =
      (functionComplexIso P G S).hom ≫
        coherentNat.postcomp P (Functor.whiskerLeft G (pre g)) := by
  have h (f : (ihom S).obj (coherentNat P G) ⟶ (ihom S).obj (coherentNat P G)) :
      (f ≫ (pre g).app (coherentNat P G)) ≫ (functionComplexIso P G T).hom =
        (f ≫ (functionComplexIso P G S).hom) ≫
          coherentNat.postcomp P (Functor.whiskerLeft G (pre g)) := by
    refine coherentNat.hom_ext_universal ?_
    rw [comap_comp_functionComplexIso, uncurry_comp_pre, CoherentFamily.comap_comp,
      familyCurry_pre, comap_universal_postcomp, comap_comp_functionComplexIso]
  simpa only [Category.id_comp] using h (𝟙 _)

theorem familyCurry_sect {d : D} (g : S ⊗ K ⟶ G.obj d) :
    familyCurry S (corepresented.sect.{u} g) = corepresented.sect (G := G ⋙ ihom S) (curry g) := by
  funext n σ
  refine discrete_tensor_hom_ext fun p => uncurry_injective ?_
  have h₁ : lift (SSet.const (Y := discrete.obj ((corepresented.{u} d).obj σ.left)) p)
      (𝟙 (Δ[n] ⊗ K)) ≫ corepresented.sect (G := G ⋙ ihom S) (curry g) n σ =
      snd Δ[n] K ≫ curry g ≫ (ihom S).map (G.map (p.down ≫ σ.hom)) :=
    lift_const_discreteDesc _ p
  rw [h₁, ← curry_natural_right, ← curry_natural_left, uncurry_curry]
  exact (congrArg uncurry (curry_natural_left _ _).symm).trans (uncurry_curry _)

theorem comap_universal_comp_unit {d : D} (f : K ⟶ G.obj d) :
    (coherentNat.universal (corepresented.{u} d ⋙ discrete) G).comap
      (f ≫ (cobar.unit G).app d) = corepresented.sect f := by
  funext n σ
  refine discrete_tensor_hom_ext fun p => ?_
  ext q ⟨t, k⟩
  change (G.map (p.down ≫ σ.hom)).app q ((SSet.yonedaEquiv.symm (f.app q k)).app q
    (SSet.stdSimplex.objEquiv.symm (𝟙 q.unop))) = (G.map (p.down ≫ σ.hom)).app q (f.app q k)
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  exact congrArg _ (Functor.map_id_apply _ _ _)

theorem map_unit_functionComplexIso (G : D ⥤ SSet.{u}) (d : D) :
    (ihom S).map ((cobar.unit G).app d) ≫
        (functionComplexIso (corepresented.{u} d ⋙ discrete) G S).hom =
      (cobar.unit (G ⋙ ihom S)).app d := by
  have h₁ : uncurry ((ihom S).map ((cobar.unit G).app d)) =
      (ihom.ev S).app (G.obj d) ≫ (cobar.unit G).app d :=
    (uncurry_eq _).trans ((ihom.ev S).naturality _)
  have h₂ : curry ((ihom.ev S).app (G.obj d)) = 𝟙 _ := by
    rw [← uncurry_id_eq_ev, curry_uncurry]
  refine coherentNat.hom_ext_universal ((comap_comp_functionComplexIso _).trans ?_)
  refine Eq.trans (congrArg (familyCurry S)
    ((congrArg (fun t => (coherentNat.universal _ G).comap t) h₁).trans
      (comap_universal_comp_unit _))) ((familyCurry_sect _).trans ?_)
  rw [h₂, ← comap_universal_comp_unit]
  exact congrArg (fun t => (coherentNat.universal _ _).comap t) (Category.id_comp _)

end ComplementaryLemmas
