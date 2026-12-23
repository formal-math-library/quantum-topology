/-
Juxtaposed values compared with coordinates along a change of labels.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.JuxtapositionLabels
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Pullback

/-!
# Juxtaposed values and coordinates

Let a monoidal functor of labels compare the values inside one disc with those of a cocone of the
half plane, after functors of the values, the first fully faithful, and let a functor of several
variables extend a juxtaposition along the first. Then the values juxtaposed inside a family
compare, along the functor of labels, with the coordinates followed by the extended functor.

## Main definitions

* `HalfPlane.Juxtaposition.valueIso`: the juxtaposed value from the coordinates.
* `HalfPlane.Juxtaposition.labelComparison`: the comparison.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge

universe w uT uS uA vA uB vB uE vE uC vC uF vF uD vD uG vG

/-- A square read along the inverses of its isomorphisms. -/
private theorem iso_inv_square {C : Type*} [Category C] {a b a' b' : C} (j : a ≅ a') (j' : b ≅ b')
    {g : a ⟶ b} {u : a' ⟶ b'} (h : g ≫ j'.hom = j.hom ≫ u) : u ≫ j'.inv = j.inv ≫ g := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- A square with a last isomorphism, read along the inverses of its isomorphisms. -/
private theorem inv_square_of_iso {C : Type*} [Category C] {a b a' b' m : C} (j : a ≅ a') (j' : b ≅ b')
    {c : a ⟶ m} (q : m ≅ b) {u : a' ⟶ b'} (h : (c ≫ q.hom) ≫ j'.hom = j.hom ≫ u) :
    u ≫ j'.inv ≫ q.inv = j.inv ≫ c := by
  rw [← Category.assoc, iso_inv_square j j' h]
  simp

namespace DiscSystem

variable {S : DiscSystem.{uS}} {T : DiscSystem.{uT}} {A : Type uA} [Category.{vA} A]
  [MonoidalCategory A] {E : Type uE} [Category.{vE} E] {E' : Type uF} [Category.{vF} E']
  {V : Value T A E} (O : Ops V) (Φ : E ⥤ E') (φ : Map S T) {r : ℕ}

omit [MonoidalCategory A] in
theorem map_eqToHom_comp {a b c : E} (h : a = b) (h' : Φ.obj a = Φ.obj b) (m : b ⟶ c) :
    Φ.map (eqToHom h ≫ m) = eqToHom h' ≫ Φ.map m := by
  subst h
  simp

/-- A renumbering pulled back and followed by a functor. -/
theorem Ops.pullback_postcomp_relabelAt (τ : Equiv.Perm (Fin r)) (e : S.Y r) (X : Fin r → A) :
    (((O.postcomp Φ).pullback φ).relabelAt τ e X).hom =
      Φ.map ((V.cast (φ.toMap_pre _ e) rfl).hom ≫ (O.relabelAt τ _ X).hom) := by
  simp [Ops.pullback, Ops.postcomp, Ops.relabelAt, Map.preIso, Value.cast, eqToHom_map,
    eqToHom_app]
  exact (map_eqToHom_comp Φ _ _ _).symm

/-- A splitting pulled back and followed by a functor. -/
theorem Ops.pullback_postcomp_fuseAt (e : S.Y (r + 1)) (X : Fin (r + 2) → A) :
    (((O.postcomp Φ).pullback φ).fuseAt e X).hom =
      Φ.map ((V.cast (φ.toMap_pre _ e) rfl).hom ≫ (O.fuseAt _ X).hom) := by
  simp [Ops.pullback, Ops.postcomp, Ops.fuseAt, Map.preIso, Value.cast, eqToHom_map, eqToHom_app]
  exact (map_eqToHom_comp Φ _ _ _).symm

/-- A forgetting pulled back and followed by a functor. -/
theorem Ops.pullback_postcomp_unitAt (e : S.Y (r + 1)) (X : Fin r → A) :
    (((O.postcomp Φ).pullback φ).unitAt e X).hom =
      Φ.map ((V.cast (φ.toMap_pre _ e) rfl).hom ≫ (O.unitAt _ X).hom) := by
  simp [Ops.pullback, Ops.postcomp, Ops.unitAt, Map.preIso, Value.cast, eqToHom_map, eqToHom_app]
  exact (map_eqToHom_comp Φ _ _ _).symm

end DiscSystem

namespace HalfPlane.Juxtaposition

open DiscSystem.LabelComparison

variable {k : Type w} [CommRing k] {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {B : Type uB} [Category.{vB} B] [MonoidalCategory B] [BraidedCategory B] [BalancedBraided B]
  [Preadditive B] [Linear k B] {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {σ : DiscCocone k B E orientation} {C₁ : Type uC} [Category.{vC} C₁]
  {E₁ : Type uF} [Category.{vF} E₁] {Y₁ : C₁ ⥤ E₁} [Y₁.Full] [Y₁.Faithful] {G : E ⥤ E₁}
  {w₁ : DiscSystem.Value (DiscSystem.conf 1) A C₁} {O₁ : DiscSystem.Ops w₁}
  {F : A ⥤ B} [F.Monoidal]
  (lam : DiscSystem.LabelComparison (O₁.postcomp Y₁) ((wholeCocone σ).ops.postcomp G) F)
  {T : DiscSystem.{uT}} {C : Type uD} [Category.{vD} C] {v : DiscSystem.Value T A C}
  {O : DiscSystem.Ops v} {n : ℕ} {y : T.Y n} {J : (Fin n → C₁) ⥤ C} (P : Juxtaposition O O₁ y J)
  {E' : Type uG} [Category.{vG} E'] {Y : C ⥤ E'} {Tn : (Fin n → E₁) ⥤ E'}
  (eT : (Functor.pi fun _ : Fin n => Y₁) ⋙ Tn ≅ J ⋙ Y) {r s : ℕ}

/-- The juxtaposed value from the coordinates at the images of the labels. -/
def valueIso (d : DiscConfiguration r n) (X : Fin r → A) :
    ((Functor.pi fun _ : Fin n => G) ⋙ Tn).obj
        (((coordValue σ n r).obj ⟨d⟩).obj ((DiscSystem.piMap F r).obj X)) ≅
      Y.obj (v.obj (T.pre d y) X) :=
  Tn.mapIso (Pi.isoMk fun _ => readAt lam d (numbering _) X) ≪≫
    eT.app _ ≪≫ Y.mapIso (P.iso d X)

omit [Y₁.Faithful] in
/-- A morphism of coordinates, read on juxtaposed values. -/
theorem valueIso_square {d : DiscConfiguration r n} {d' : DiscConfiguration s n}
    {X : Fin r → A} {X' : Fin s → A}
    {f : ∀ i, ((coordValue σ n r).obj ⟨d⟩).obj ((DiscSystem.piMap F r).obj X) i ⟶
      ((coordValue σ n s).obj ⟨d'⟩).obj ((DiscSystem.piMap F s).obj X') i}
    {u : v.obj (T.pre d y) X ⟶ v.obj (T.pre d' y) X'}
    (hu : ∀ t, (∀ i, G.map (f i) ≫ (readAt lam d' (numbering _) X').hom =
        (readAt lam d (numbering _) X).hom ≫ Y₁.map (t i)) →
      J.map t ≫ (P.iso d' X').hom = (P.iso d X).hom ≫ u) :
    ((Functor.pi fun _ : Fin n => G) ⋙ Tn).map f ≫ (valueIso lam P eT d' X').hom =
      (valueIso lam P eT d X).hom ≫ Y.map u := by
  let t := fun i => Y₁.preimage ((readAt lam d (numbering _) X).inv ≫ G.map (f i) ≫
    (readAt lam d' (numbering _) X').hom)
  have ht : ∀ i, G.map (f i) ≫ (readAt lam d' (numbering _) X').hom =
      (readAt lam d (numbering _) X).hom ≫ Y₁.map (t i) := fun i => by simp [t]
  have h₁ : (Functor.pi fun _ : Fin n => G).map f ≫
      (Pi.isoMk fun _ => readAt lam d' (numbering _) X').hom =
      (Pi.isoMk fun _ => readAt lam d (numbering _) X).hom ≫
        (Functor.pi fun _ : Fin n => Y₁).map t := funext ht
  have h₂ := eT.hom.naturality t
  simp only [valueIso, Iso.trans_hom, Functor.mapIso_hom]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Tn.map_comp _ _).symm.trans
    ((congrArg Tn.map h₁).trans (Tn.map_comp _ _)))).trans ((Category.assoc _ _ _).trans
      (Eq.trans (whisker_eq _ ?_) (Category.assoc _ _ _).symm)))
  refine ((reassoc_of% h₂) _).trans (Eq.trans (whisker_eq _ ?_) (Category.assoc _ _ _).symm)
  exact (Y.map_comp _ _).symm.trans ((congrArg Y.map (hu t ht)).trans (Y.map_comp _ _))

/-- The juxtaposed value is natural in the labels. -/
theorem valueIso_natural (d : DiscConfiguration r n) {X X' : Fin r → A} (φ : X ⟶ X') :
    ((Functor.pi fun _ : Fin n => G) ⋙ Tn).map
        (((coordValue σ n r).obj ⟨d⟩).map ((DiscSystem.piMap F r).map φ)) ≫
        (valueIso lam P eT d X').hom =
      (valueIso lam P eT d X).hom ≫ Y.map (((v r).obj ⟨T.pre d y⟩).map φ) :=
  valueIso_square lam P eT fun t ht => by
    obtain rfl : t = fun i => ((w₁ _).obj ⟨subConfig d (numbering _)⟩).map
        fun a => φ (numbering (Fibre (Mor.ofConfig d).index i) a).1 := funext fun i =>
      Y₁.map_injective ((cancel_epi _).1 ((ht i).symm.trans (readAt_natural lam d _ φ)))
    exact P.natural d φ

/-- The juxtaposed value follows paths of configurations. -/
theorem valueIso_transport {d d' : DiscConfiguration r n} (p : Path d d') (X : Fin r → A) :
    ((Functor.pi fun _ : Fin n => G) ⋙ Tn).map (((coordValue σ n r).map (X := ⟨d⟩) (Y := ⟨d'⟩)
        (Path.Homotopic.Quotient.mk p)).app ((DiscSystem.piMap F r).obj X)) ≫
        (valueIso lam P eT d' X).hom =
      (valueIso lam P eT d X).hom ≫
        Y.map (v.transport (p.map ((T.orbitMap y).toMap r).continuous) X).hom :=
  valueIso_square lam P eT fun t ht => P.transport p X t fun i _ ν ν' hν =>
    comp_eq_of_read _ _ (ht i) _ _ _ _ (readAt_renumberAt lam d ν X)
      (readAt_renumberAt lam d' ν' X) (readAt_map lam p ν ν' hν X)

/-- The juxtaposed value follows renumberings. -/
theorem valueIso_relabel (τ : Equiv.Perm (Fin r)) (d : DiscConfiguration r n) (X : Fin r → A) :
    ((Functor.pi fun _ : Fin n => G) ⋙ Tn).map
        ((coordOps σ n).relabelAt τ d ((DiscSystem.piMap F r).obj X)).hom ≫
        (valueIso lam P eT d X).hom =
      (valueIso lam P eT _ (X ∘ τ)).hom ≫
        Y.map ((v.cast (T.pre_pre (DiscConfiguration.relabel τ) d y).symm rfl).hom ≫
          (O.relabelAt τ (T.pre d y) X).hom) :=
  valueIso_square lam P eT fun t ht => P.relabel τ d X t fun i _ μ ν h =>
    comp_eq_of_read _ _ (ht i) _ _ _ _ (readAt_renumberAt lam _ μ (X ∘ τ))
      (readAt_renumberAt lam d ν X) (readAt_relabel lam τ d μ ν h X)

/-- The juxtaposed value follows splittings. -/
theorem valueIso_fuse (d : DiscConfiguration (r + 1) n) (X : Fin (r + 2) → A) :
    ((Functor.pi fun _ : Fin n => G) ⋙ Tn).map
        (((coordOps σ n).fuseAt d ((DiscSystem.piMap F _).obj X)).hom ≫
          ((coordValue σ n (r + 1)).obj ⟨d⟩).map (mergeImages X).hom) ≫
        (valueIso lam P eT d ((DiscTuple.merge A r).obj X)).hom =
      (valueIso lam P eT _ X).hom ≫
        Y.map ((v.cast (T.pre_pre (DiscConfiguration.pair r) d y).symm rfl).hom ≫
          (O.fuseAt (T.pre d y) X).hom) :=
  valueIso_square lam P eT fun t ht => P.fuse d X t
    (fun i h _ ν hX => comp_eq_of_read _ _ (ht i) _ _ _ _ (readAt_renumberAt lam _ _ X)
      (readAt_renumberAt lam d _ _) (readAt_fuse lam d h ν X hX))
    (fun i h _ μ ν hμ hX => comp_eq_of_read _ _ (ht i) _ _ _ _ (readAt_renumberAt lam _ μ X)
      (readAt_renumberAt lam d ν _) (readAt_fuse_of_ne lam d h μ ν hμ X hX))

/-- The juxtaposed value follows forgettings. -/
theorem valueIso_unit (d : DiscConfiguration (r + 1) n) (X : Fin r → A) :
    ((Functor.pi fun _ : Fin n => G) ⋙ Tn).map
        (((coordOps σ n).unitAt d ((DiscSystem.piMap F _).obj X)).hom ≫
          ((coordValue σ n (r + 1)).obj ⟨d⟩).map (addUnitImages X).hom) ≫
        (valueIso lam P eT d ((DiscTuple.addUnit A r).obj X)).hom =
      (valueIso lam P eT _ X).hom ≫
        Y.map ((v.cast (T.pre_pre (DiscConfiguration.drop r) d y).symm rfl).hom ≫
          (O.unitAt (T.pre d y) X).hom) :=
  valueIso_square lam P eT fun t ht => P.unit d X t
    (fun i h _ ν hX => comp_eq_of_read _ _ (ht i) _ _ _ _ (readAt_renumberAt lam _ _ X)
      (readAt_renumberAt lam d _ _) (readAt_unit lam d h ν X hX))
    (fun i h _ μ ν hμ hX => comp_eq_of_read _ _ (ht i) _ _ _ _ (readAt_renumberAt lam _ μ X)
      (readAt_renumberAt lam d ν _) (readAt_unit_of_ne lam d h μ ν hμ X hX))

/-- **Juxtaposed values compare with the coordinates followed by the extended juxtaposition.** -/
def labelComparison :
    DiscSystem.LabelComparison ((O.postcomp Y).pullback (T.orbitMap y))
      ((coordOps σ n).postcomp ((Functor.pi fun _ : Fin n => G) ⋙ Tn)) F where
  app r := NatIso.ofComponents
    (fun d => NatIso.ofComponents (fun X => (valueIso lam P eT d.as X).symm)
      fun {X X'} φ => iso_inv_square _ _ (valueIso_natural lam P eT d.as φ))
    (by
      rintro ⟨d⟩ ⟨d'⟩ g
      obtain ⟨p⟩ := g
      exact NatTrans.ext (funext fun X => iso_inv_square _ _ (valueIso_transport lam P eT p X)))
  relabel_comm τ d X := by
    rw [DiscSystem.Ops.pullback_postcomp_relabelAt]
    exact iso_inv_square _ _ (valueIso_relabel lam P eT τ d X)
  fuse_comm {r} d X := by
    have hm : DiscSystem.TupleHom.merge (F := F) (X := X)
        (𝟙 ((DiscSystem.piMap F _).obj X)) = (mergeImages X).inv :=
      (Iso.comp_hom_eq_id _).1 (merge_comp_mergeImages X)
    rw [DiscSystem.Ops.pullback_postcomp_fuseAt, hm]
    exact inv_square_of_iso _ _
      ((((coordValue σ n).postcomp ((Functor.pi fun _ : Fin n => G) ⋙ Tn)) (r + 1)).obj
        ⟨d⟩ |>.mapIso (mergeImages X))
      ((congrArg (· ≫ _) (((Functor.pi fun _ : Fin n => G) ⋙ Tn).map_comp _ _).symm).trans
        (valueIso_fuse lam P eT d X))
  unit_comm {r} d X := by
    have hm : DiscSystem.TupleHom.addUnit (F := F) (X := X)
        (𝟙 ((DiscSystem.piMap F _).obj X)) = (addUnitImages X).inv :=
      (Iso.comp_hom_eq_id _).1 (addUnit_comp_addUnitImages X)
    rw [DiscSystem.Ops.pullback_postcomp_unitAt, hm]
    exact inv_square_of_iso _ _
      ((((coordValue σ n).postcomp ((Functor.pi fun _ : Fin n => G) ⋙ Tn)) (r + 1)).obj
        ⟨d⟩ |>.mapIso (addUnitImages X))
      ((congrArg (· ≫ _) (((Functor.pi fun _ : Fin n => G) ⋙ Tn).map_comp _ _).symm).trans
        (valueIso_unit lam P eT d X))

end HalfPlane.Juxtaposition

end FactorizationHomology.Bridge

end
