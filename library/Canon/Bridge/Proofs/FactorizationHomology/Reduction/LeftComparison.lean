/-
The left half of a map of pairs from two comparisons of actions.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ActedComparison
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftComap
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftModule

/-!
# The left half of a map of pairs

An action carried to a second one, and that to attachments, is carried to attachments.  Laws at a
distinguished object carried by the two comparisons are laws of the composite there, and, when the
attachments are coherent at its image, the composite is the left half of a map of pairs.

* `FactorizationHomology.Bridge.carriedIso`: the composite comparison.
* `carriedIso_natural`, `carriedIso_natural_disc`, `carried_tensor`, `carried_loop`.
* `leftMap_comm`: the three equations of the left half of a map of pairs.
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace FactorizationHomology.Bridge

universe v u uE uD uE' uM uM'

variable {A : Type u} [Category.{v} A] {E : Type uE} [Category.{v} E] {D : Type uD}
  [Category.{v} D] {E' : Type uE'} [Category.{v} E'] {act : A ⥤ E ⥤ E} {F : A ⥤ D ⥤ D}
  {T : A ⥤ E' ⥤ E'} {Φ : E ⥤ D} {σ : D ⥤ E'}
  (ψ : act ⋙ (Functor.whiskeringRight E E D).obj Φ ≅ F ⋙ (Functor.whiskeringLeft E D D).obj Φ)
  (α : F ⋙ (Functor.whiskeringRight D D E').obj σ ≅ T ⋙ (Functor.whiskeringLeft D E' E').obj σ)

/-- An action carried along two comparisons. -/
def carriedIso (P : E) (a : A) :
    (Φ ⋙ σ).obj ((act.obj a).obj P) ≅ (T.obj a).obj ((Φ ⋙ σ).obj P) :=
  σ.mapIso ((ψ.app a).app P) ≪≫ (α.app a).app (Φ.obj P)

theorem carriedIso_hom (P : E) (a : A) :
    (carriedIso ψ α P a).hom = σ.map ((ψ.hom.app a).app P) ≫ (α.hom.app a).app (Φ.obj P) :=
  rfl

/-- It is natural in the object. -/
theorem carriedIso_natural {P P' : E} (g : P ⟶ P') (a : A) :
    (Φ ⋙ σ).map ((act.obj a).map g) ≫ (carriedIso ψ α P' a).hom =
      (carriedIso ψ α P a).hom ≫ (T.obj a).map ((Φ ⋙ σ).map g) := by
  have h₁ : Φ.map ((act.obj a).map g) ≫ (ψ.hom.app a).app P' =
      (ψ.hom.app a).app P ≫ (F.obj a).map (Φ.map g) := (ψ.hom.app a).naturality g
  have h₂ : σ.map ((F.obj a).map (Φ.map g)) ≫ (α.hom.app a).app (Φ.obj P') =
      (α.hom.app a).app (Φ.obj P) ≫ (T.obj a).map (σ.map (Φ.map g)) :=
    (α.hom.app a).naturality (Φ.map g)
  simp only [carriedIso_hom, Functor.comp_map, Category.assoc]
  rw [← σ.map_comp_assoc, h₁, σ.map_comp_assoc, h₂]

/-- It is natural in the disc. -/
theorem carriedIso_natural_disc (P : E) {a a' : A} (h : a ⟶ a') :
    (Φ ⋙ σ).map ((act.map h).app P) ≫ (carriedIso ψ α P a').hom =
      (carriedIso ψ α P a).hom ≫ (T.map h).app ((Φ ⋙ σ).obj P) := by
  have h₁ : Φ.map ((act.map h).app P) ≫ (ψ.hom.app a').app P =
      (ψ.hom.app a).app P ≫ (F.map h).app (Φ.obj P) := congr_app (ψ.hom.naturality h) P
  have h₂ : σ.map ((F.map h).app (Φ.obj P)) ≫ (α.hom.app a').app (Φ.obj P) =
      (α.hom.app a).app (Φ.obj P) ≫ (T.map h).app (σ.obj (Φ.obj P)) :=
    congr_app (α.hom.naturality h) (Φ.obj P)
  simp only [carriedIso_hom, Functor.comp_map, Category.assoc]
  rw [← σ.map_comp_assoc, h₁, σ.map_comp_assoc, h₂]
  rfl

variable {O : E} {V : D} (o : Φ.obj O ≅ V)

/-- The comparison at the distinguished object, read at the value. -/
theorem carriedIso_comp_value (a : A) :
    (carriedIso ψ α O a).hom ≫ (T.obj a).map (σ.map o.hom) =
      σ.map ((ψ.hom.app a).app O ≫ (F.obj a).map o.hom) ≫ (α.hom.app a).app V := by
  rw [carriedIso_hom, σ.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((α.hom.app a).naturality o.hom).symm

/-- Acting twice at the distinguished object, read at the value. -/
theorem carriedIso_comp_value_twice (a b : A) :
    (carriedIso ψ α ((act.obj a).obj O) b).hom ≫ (T.obj b).map ((carriedIso ψ α O a).hom ≫
        (T.obj a).map (σ.map o.hom)) =
      σ.map ((ψ.hom.app b).app ((act.obj a).obj O) ≫
          (F.obj b).map ((ψ.hom.app a).app O ≫ (F.obj a).map o.hom)) ≫
        (α.hom.app b).app ((F.obj a).obj V) ≫ (T.obj b).map ((α.hom.app a).app V) := by
  rw [carriedIso_comp_value, (T.obj b).map_comp, carriedIso_hom, Category.assoc,
    σ.map_comp ((ψ.hom.app b).app ((act.obj a).obj O)), Category.assoc]
  exact congrArg (_ ≫ ·) ((α.hom.app b).naturality_assoc
    ((ψ.hom.app a).app O ≫ (F.obj a).map o.hom) _).symm

/-- A product carried by the two comparisons is carried by the composite. -/
theorem carried_tensor {a b c : A} {m : (act.obj b).obj ((act.obj a).obj O) ⟶ (act.obj c).obj O}
    {t : (F.obj b).obj ((F.obj a).obj V) ⟶ (F.obj c).obj V}
    {s : ∀ X : E', (T.obj b).obj ((T.obj a).obj X) ⟶ (T.obj c).obj X}
    (hs : ∀ {X Y : E'} (g : X ⟶ Y),
      (T.obj b).map ((T.obj a).map g) ≫ s Y = s X ≫ (T.obj c).map g)
    (h₁ : Φ.map m ≫ (ψ.hom.app c).app O ≫ (F.obj c).map o.hom =
      ((ψ.hom.app b).app ((act.obj a).obj O) ≫
        (F.obj b).map ((ψ.hom.app a).app O ≫ (F.obj a).map o.hom)) ≫ t)
    (h₂ : σ.map t ≫ (α.hom.app c).app V =
      ((α.hom.app b).app ((F.obj a).obj V) ≫ (T.obj b).map ((α.hom.app a).app V)) ≫ s (σ.obj V)) :
    (Φ ⋙ σ).map m ≫ (carriedIso ψ α O c).hom =
      (carriedIso ψ α ((act.obj a).obj O) b).hom ≫ (T.obj b).map (carriedIso ψ α O a).hom ≫
        s ((Φ ⋙ σ).obj O) := by
  rw [← cancel_mono ((T.obj c).map (σ.map o.hom)), Category.assoc, Category.assoc, Category.assoc,
    ← hs, carriedIso_comp_value, ← (T.obj b).map_comp_assoc,
    ← Category.assoc (carriedIso ψ α ((act.obj a).obj O) b).hom, carriedIso_comp_value_twice,
    Category.assoc, ← h₂, Functor.comp_map, ← σ.map_comp_assoc, h₁, σ.map_comp_assoc]

/-- A loop at an attached disc carried by the two comparisons is carried by the composite. -/
theorem carried_loop {a b : A} {m : (act.obj b).obj ((act.obj a).obj O) ⟶ _}
    {t : (F.obj b).obj ((F.obj a).obj V) ⟶ (F.obj b).obj ((F.obj a).obj V)}
    {l : ∀ X : E', (T.obj b).obj X ⟶ (T.obj b).obj X}
    (hl : ∀ {X Y : E'} (g : X ⟶ Y), (T.obj b).map g ≫ l Y = l X ≫ (T.obj b).map g)
    (h₁ : Φ.map m ≫ (ψ.hom.app b).app ((act.obj a).obj O) ≫
        (F.obj b).map ((ψ.hom.app a).app O ≫ (F.obj a).map o.hom) =
      ((ψ.hom.app b).app ((act.obj a).obj O) ≫
        (F.obj b).map ((ψ.hom.app a).app O ≫ (F.obj a).map o.hom)) ≫ t)
    (h₂ : σ.map t ≫ (α.hom.app b).app ((F.obj a).obj V) ≫ (T.obj b).map ((α.hom.app a).app V) =
      ((α.hom.app b).app ((F.obj a).obj V) ≫ (T.obj b).map ((α.hom.app a).app V)) ≫
        l ((T.obj a).obj (σ.obj V))) :
    (Φ ⋙ σ).map m ≫ (carriedIso ψ α ((act.obj a).obj O) b).hom ≫
        (T.obj b).map (carriedIso ψ α O a).hom =
      ((carriedIso ψ α ((act.obj a).obj O) b).hom ≫ (T.obj b).map (carriedIso ψ α O a).hom) ≫
        l ((T.obj a).obj ((Φ ⋙ σ).obj O)) := by
  rw [← cancel_mono ((T.obj b).map ((T.obj a).map (σ.map o.hom)))]
  simp only [Category.assoc, ← hl, ← Functor.map_comp]
  rw [carriedIso_comp_value_twice, ← (T.obj b).map_comp_assoc,
    ← Category.assoc (carriedIso ψ α ((act.obj a).obj O) b).hom, carriedIso_comp_value_twice,
    Category.assoc, Functor.comp_map, ← σ.map_comp_assoc, h₁, σ.map_comp_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (h₂.trans (Category.assoc _ _ _))

section Left

attribute [local instance] endofunctorMonoidalCategory

variable [MonoidalCategory A] [BraidedCategory A] [act.Monoidal] (L : Canon.LoopedAction act)
  {M : Type uM} [Category.{v} M] [MonoidalLeftAction A M] [Canon.BraidedModuleCategory A M]
  {M' : Type uM'} [Category.{v} M'] {d : AttachmentPair A E' M'}
  (mulIso : ∀ a b : A, a ⊗ b ≅ (d.mul.obj a).obj b) (oneIso : 𝟙_ A ≅ d.one)
  {G : E ⥤ A} [HasCoequalizers E] [G.ReflectsIsomorphisms]
  [PreservesColimitsOfShape WalkingParallelPair G]
  [∀ a : A, PreservesColimitsOfShape WalkingParallelPair (act.obj a)]
  (adj : act.flip.obj O ⊣ G) {Ψ : E ⥤ E'} [PreservesColimitsOfShape WalkingParallelPair Ψ]
  (χ : ∀ (P : E) (a : A), Ψ.obj ((act.obj a).obj P) ≅ (d.out.obj a).obj (Ψ.obj P))

/-- Attaching twice, as attaching the tensor product. -/
abbrev attachTensor (X : E') (a b : A) :
    (d.out.obj b).obj ((d.out.obj a).obj X) ≅ (d.out.obj (a ⊗ b)).obj X :=
  d.assocOut X a b ≪≫ (d.out.mapIso (mulIso a b).symm).app X

include adj in
/-- **The left half of a map of pairs**, from the product and the loop at the distinguished object
and the coherence of the attachments at its image. -/
theorem leftMap_comm
    (hχ : ∀ {P P' : E} (g : P ⟶ P') (a : A),
      Ψ.map ((act.obj a).map g) ≫ (χ P' a).hom = (χ P a).hom ≫ (d.out.obj a).map (Ψ.map g))
    (hχ' : ∀ {a a' : A} (h : a ⟶ a'),
      Ψ.map ((act.map h).app O) ≫ (χ O a').hom = (χ O a).hom ≫ (d.out.map h).app (Ψ.obj O))
    (hd : ∀ {X Y : E'} (g : X ⟶ Y) (a b : A),
      (d.out.obj b).map ((d.out.obj a).map g) ≫ (d.assocOut Y a b).hom =
        (d.assocOut X a b).hom ≫ (d.out.obj _).map g)
    (hdu : ∀ {X Y : E'} (g : X ⟶ Y),
      (d.out.obj d.one).map g ≫ (d.unitOut Y).hom = (d.unitOut X).hom ≫ g)
    (hdl : ∀ {X Y : E'} (g : X ⟶ Y) (a : A),
      (d.out.obj a).map g ≫ (d.loopOut Y a).hom = (d.loopOut X a).hom ≫ (d.out.obj a).map g)
    (h₀ : ∀ a b : A, Ψ.map ((μ act a b).app O) ≫ (χ O (a ⊗ b)).hom =
      (χ ((act.obj a).obj O) b).hom ≫ (d.out.obj b).map (χ O a).hom ≫
        (attachTensor mulIso (Ψ.obj O) a b).hom)
    (hpent : ∀ c a b : A, (d.out.obj b).map (attachTensor mulIso (Ψ.obj O) c a).hom ≫
        (attachTensor mulIso (Ψ.obj O) (c ⊗ a) b).hom ≫ (d.out.map (α_ c a b).hom).app (Ψ.obj O) =
      (attachTensor mulIso ((d.out.obj c).obj (Ψ.obj O)) a b).hom ≫
        (attachTensor mulIso (Ψ.obj O) c (a ⊗ b)).hom)
    (htri : ∀ c : A, (attachTensor mulIso (Ψ.obj O) c (𝟙_ A)).hom ≫
        (d.out.map (ρ_ c).hom).app (Ψ.obj O) =
      (d.out.map oneIso.hom).app ((d.out.obj c).obj (Ψ.obj O)) ≫
        (d.unitOut ((d.out.obj c).obj (Ψ.obj O))).hom)
    (hl₀ : ∀ c a : A, Ψ.map ((L.loop a).hom.app ((act.obj c).obj O)) ≫
        (χ ((act.obj c).obj O) a).hom ≫ (d.out.obj a).map (χ O c).hom =
      ((χ ((act.obj c).obj O) a).hom ≫ (d.out.obj a).map (χ O c).hom) ≫
        (d.loopOut ((d.out.obj c).obj (Ψ.obj O)) a).hom) :
    (∀ (P : E) (a b : A), Ψ.map ((moduleAttachments M L).assocOut P a b).hom ≫
        (χ P (a ⊗ b)).hom ≫ (d.out.map (mulIso a b).hom).app (Ψ.obj P) =
      (χ ((act.obj a).obj P) b).hom ≫ (d.out.obj b).map (χ P a).hom ≫
        (d.assocOut (Ψ.obj P) a b).hom) ∧
    (∀ P : E, Ψ.map ((moduleAttachments M L).unitOut P).hom =
      (χ P (𝟙_ A)).hom ≫ (d.out.map oneIso.hom).app (Ψ.obj P) ≫ (d.unitOut (Ψ.obj P)).hom) ∧
    ∀ (P : E) (a : A), Ψ.map ((moduleAttachments M L).loopOut P a).hom ≫ (χ P a).hom =
      (χ P a).hom ≫ (d.loopOut (Ψ.obj P) a).hom := by
  have hs : ∀ {X Y : E'} (g : X ⟶ Y) (a b : A),
      (d.out.obj b).map ((d.out.obj a).map g) ≫ (attachTensor mulIso Y a b).hom =
        (attachTensor mulIso X a b).hom ≫ (d.out.obj (a ⊗ b)).map g := fun g a b => by
    simp only [attachTensor, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% (hd g a b), (d.out.map (mulIso a b).symm.hom).naturality g]
  refine ⟨fun P a b => ?_, fun P => ?_, fun P a => ?_⟩
  · refine (reassoc_of% (actedComparison_tensor adj Ψ χ hχ hχ' (attachTensor mulIso) hs h₀ hpent P
      a b)) _ |>.trans ?_
    simp only [attachTensor, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
      Category.assoc]
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.comp_id]
  · refine (actedComparison_unit adj Ψ χ hχ hχ' (attachTensor mulIso) h₀
      (fun X => (d.out.map oneIso.hom).app X ≫ (d.unitOut X).hom) (fun {X Y} g => ?_) htri P)
    rw [reassoc_of% ((d.out.map oneIso.hom).naturality g), hdu, Category.assoc]
  · exact actedComparison_loop adj Ψ χ hχ a (L.loop a).hom (fun X => (d.loopOut X a).hom)
      (fun g => hdl g a) (fun c => hl₀ c a) P

end Left

end FactorizationHomology.Bridge
