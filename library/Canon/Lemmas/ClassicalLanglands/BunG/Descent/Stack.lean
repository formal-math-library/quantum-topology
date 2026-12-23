/-
Bundles form a stack for the étale topology.
-/
import Canon.Lemmas.CategoryTheory.FiberedCategory.StackCriterion
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Fibred
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Members
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Torsor
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant

/-!
# Bundles form a stack for the étale topology

For a group scheme affine over the base, families of torsors on `C × S` and their isomorphisms
descend along étale covering sieves of the test scheme `S`.

## Main results

* `ClassicalLanglands.Bun.isStackInGroupoids`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.SieveDescent

namespace ClassicalLanglands.Bun

variable {B : Scheme.{u}} {C G : Over B} [GrpObj G]

set_option backward.isDefEq.respectTransparency.types false in
/-- Maps of families glue uniquely along fppf covering sieves. -/
theorem gluesHom_fppf :
    (toBase : Bun C G ⥤ Over B).GluesHom (Scheme.fppfTopology.over B) := by
  intro a b (g : a.base ⟶ b.base) (R : Sieve a.base) hR m hbase hnat
  replace hbase : ∀ (c : Bun C G) (φ : c ⟶ a) (h : R φ.base),
      (m c φ h).base = φ.base ≫ g := hbase
  have mcongr : ∀ {c : Bun C G} {φ φ' : c ⟶ a} (_ : φ = φ') (h : R φ.base) (h' : R φ'.base),
      m c φ h = m c φ' h' := by
    intro c φ φ' e h h'
    subst e
    rfl
  have hRT : productSieve C R ∈ Scheme.fppfTopology (C ⊗ a.base).left := productSieve_mem C hR
  let P (i : (productSieve C R).arrows.category) := a.torsor.pullback (memberι i)
  let c (i : (productSieve C R).arrows.category) : Bun C G :=
    ⟨member i, a.torsor.pullback (C ◁ (memberι i ≫ snd C a.base))⟩
  let φ (i : (productSieve C R).arrows.category) : c i ⟶ a :=
    { base := memberι i ≫ snd C a.base, map := .ofPullback _ _ }
  let l (i : (productSieve C R).arrows.category) :
      SchemeTorsor.MapOver (memberSection i) (P i) (c i).torsor :=
    (φ i).map.lift (.ofPullback a.torsor (memberι i)) _ (memberSection_memberι i)
  let M (i : (productSieve C R).arrows.category) : (P i).tot ⟶ b.torsor.tot :=
    (l i).hom ≫ (m (c i) (φ i) (memberι_snd_mem i)).map.hom
  have hz : ∀ i : (productSieve C R).arrows.category,
      IsPullback (a.torsor.pullbackFst (memberι i)) (P i).proj a.torsor.proj (memberι i) :=
    fun i ↦ a.torsor.isPullback_pullbackFst _
  have hl : ∀ i, (l i).hom ≫ (φ i).map.hom = a.torsor.pullbackFst (memberι i) :=
    fun i ↦ SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  obtain ⟨n, hn, -⟩ := existsUnique_glue hRT a.torsor.proj hz M fun {i j} u v h₁ h₂ ↦ by
    have hw : memberMap u ≫ memberι j ≫ snd C a.base = memberι i ≫ snd C a.base :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd C a.base) (memberMap_memberι u))
    have hw' : (C ◁ memberMap u) ≫ C ◁ (φ j).base = C ◁ (φ i).base := by
      rw [← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (C ◁ ·) hw
    let ψ : c i ⟶ c j := { base := memberMap u, map := (φ j).map.lift (φ i).map _ hw' }
    have hψ : ψ ≫ φ j = φ i :=
      Hom.ext' hw (SchemeTorsor.MapOver.lift_hom_fst (φ j).map (φ i).map _ hw')
    have hv : v ≫ (l j).hom = (l i).hom ≫ ψ.map.hom := by
      apply (φ j).map.isPullback.hom_ext
      · rw [Category.assoc, hl, h₁, Category.assoc,
          show ψ.map.hom ≫ (φ j).map.hom = _ from congrArg (fun f ↦ f.map.hom) hψ, hl]
      · rw [Category.assoc, (l j).isPullback.w, reassoc_of% h₂, Category.assoc,
          ψ.map.isPullback.w, reassoc_of% (l i).isPullback.w, memberMap_memberSection]
    show v ≫ (l j).hom ≫ _ = (l i).hom ≫ _
    rw [reassoc_of% hv]
    exact congrArg (fun f ↦ (l i).hom ≫ f.map.hom) ((hnat _ _ ψ (φ j) _).trans (mcongr hψ _ _))
  have hproj : n ≫ b.torsor.proj = a.torsor.proj ≫ C ◁ g :=
    hom_ext_of_isPullback hRT a.torsor.proj hz fun i ↦ by
      rw [← Category.assoc, hn i, Category.assoc, (m (c i) (φ i) _).map.isPullback.w,
        reassoc_of% (l i).isPullback.w, hbase,
        show (φ i).base = memberι i ≫ snd C a.base from rfl, MonoidalCategory.whiskerLeft_comp,
        reassoc_of% memberSection_memberι i, reassoc_of% (hz i).w]
  have hact : a.torsor.act ≫ n = lift (fst _ _ ≫ n) (snd _ _) ≫ b.torsor.act := by
    refine hom_ext_of_isPullback hRT (fst a.torsor.tot G ≫ a.torsor.proj)
      (fun i ↦ (isPullback_map_fst (a.torsor.pullbackFst (memberι i)) G).paste_vert (hz i))
      fun i ↦ ?_
    have h := ((l i).comp (m (c i) (φ i) (memberι_snd_mem i)).map).act_hom
    change (P i).act ≫ M i = lift (fst _ _ ≫ M i) (snd _ _) ≫ b.torsor.act at h
    rw [← reassoc_of% a.torsor.act_pullbackFst (memberι i), hn i, h, comp_lift_assoc,
      lift_fst_assoc, lift_snd, Category.assoc, hn i]
  let nHom : a ⟶ b :=
    { base := g
      map := ⟨n, SchemeTorsor.isPullback_of_equivariant n hproj hact, hact⟩ }
  refine ⟨nHom, ⟨rfl, fun d ψ (hψ : R ψ.base) ↦ ?_⟩, fun n' hn' ↦ ?_⟩
  · let i : (productSieve C R).arrows.category := obj (C ◁ ψ.base).left (whiskerLeft_mem hψ)
    let ι : C ⊗ d.base ≅ member i := productIso hψ
    have hι : ι.hom ≫ memberι i = C ◁ ψ.base := productIso_hom_memberι hψ
    have hw : (ι.inv ≫ snd C d.base) ≫ ψ.base = memberι i ≫ snd C a.base := by
      rw [Category.assoc, ← whiskerLeft_snd C ψ.base, ← hι]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hw' : (C ◁ (ι.inv ≫ snd C d.base)) ≫ C ◁ ψ.base = C ◁ (φ i).base := by
      rw [← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (C ◁ ·) hw
    let χ : c i ⟶ d := { base := ι.inv ≫ snd C d.base, map := ψ.map.lift (φ i).map _ hw' }
    have hχ : χ ≫ ψ = φ i :=
      Hom.ext' hw (SchemeTorsor.MapOver.lift_hom_fst ψ.map (φ i).map _ hw')
    have hmχ : m (c i) (φ i) (memberι_snd_mem i) = χ ≫ m d ψ hψ :=
      ((hnat _ _ χ ψ hψ).trans (mcongr hχ _ _)).symm
    let κ : d.torsor.tot ⟶ (P i).tot := (hz i).lift ψ.map.hom (d.torsor.proj ≫ ι.hom)
      (by rw [ψ.map.isPullback.w, Category.assoc, hι])
    have hκ : κ ≫ (l i).hom ≫ χ.map.hom = 𝟙 _ := by
      apply ψ.map.isPullback.hom_ext
      · rw [Category.assoc, Category.assoc,
          show χ.map.hom ≫ ψ.map.hom = _ from congrArg (fun f ↦ f.map.hom) hχ, hl,
          IsPullback.lift_fst, Category.id_comp]
      · rw [Category.assoc, Category.assoc, χ.map.isPullback.w,
          reassoc_of% (l i).isPullback.w, memberSection_productIso_inv_snd hψ,
          ← Category.assoc, IsPullback.lift_snd, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp]
    refine Hom.ext' (hbase d ψ hψ).symm ?_
    show ψ.map.hom ≫ n = _
    rw [← (hz i).lift_fst ψ.map.hom (d.torsor.proj ≫ ι.hom)
      (by rw [ψ.map.isPullback.w, Category.assoc, hι]), Category.assoc, hn i]
    show κ ≫ (l i).hom ≫ _ = _
    rw [hmχ, comp_hom, reassoc_of% hκ]
  · refine Hom.ext' hn'.1 (hom_ext_of_isPullback hRT a.torsor.proj hz fun i ↦ ?_)
    show a.torsor.pullbackFst (memberι i) ≫ n'.map.hom = _ ≫ n
    rw [hn i, ← hl i, Category.assoc]
    exact congrArg (fun f ↦ (l i).hom ≫ f.map.hom) (hn'.2 (c i) (φ i) (memberι_snd_mem i))

/-- Maps of families glue uniquely along étale covering sieves. -/
theorem gluesHom : (toBase : Bun C G ⥤ Over B).GluesHom (Scheme.etaleTopology.over B) :=
  fun _ _ g R hR ↦ gluesHom_fppf g R (etaleTopology_le_fppfTopology _ hR)

set_option backward.isDefEq.respectTransparency.types false in
/-- Families of torsors under an affine group descend along fppf covering sieves. -/
theorem gluesObj_fppf [IsAffineHom G.hom] :
    (toBase : Bun C G ⥤ Over B).GluesObj (Scheme.fppfTopology.over B) := by
  intro S R hR D hD _
  have hobj : ∀ j : R.arrows.category, (D.obj j).base = j.obj.left :=
    fun j ↦ Functor.congr_obj hD j
  have hmap : ∀ {j j' : R.arrows.category} (u : j ⟶ j'), (D.map u).base =
      eqToHom (hobj j) ≫ u.hom.left ≫ eqToHom (hobj j').symm := fun u ↦ Functor.congr_hom hD u
  let jj (i : (productSieve C R).arrows.category) : R.arrows.category :=
    R.arrows.categoryMk (memberι i ≫ snd C S) (memberι_snd_mem i)
  let ju {i i' : (productSieve C R).arrows.category} (u : i ⟶ i') : jj i ⟶ jj i' :=
    ObjectProperty.homMk (Over.homMk (memberMap u)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd C S) (memberMap_memberι u))))
  let κ (i : (productSieve C R).arrows.category) : member i ⟶ C ⊗ (D.obj (jj i)).base :=
    memberSection i ≫ C ◁ eqToHom (hobj (jj i)).symm
  obtain ⟨P, ⟨π⟩⟩ : ∃ P : ∀ i : (productSieve C R).arrows.category, SchemeTorsor G (member i),
      Nonempty (∀ i, SchemeTorsor.MapOver (κ i) (P i) (D.obj (jj i)).torsor) :=
    ⟨fun i ↦ (D.obj (jj i)).torsor.pullback (κ i), ⟨fun i ↦ .ofPullback _ (κ i)⟩⟩
  have hju : ∀ {i i'} (u : i ⟶ i'), memberMap u ≫ κ i' = κ i ≫ C ◁ (D.map (ju u)).base := by
    intro i i' u
    simp only [κ, memberMap_memberSection_assoc, hmap, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp]
    simp [ju]
  obtain ⟨ν, hν⟩ : ∃ ν : ∀ {i i' : (productSieve C R).arrows.category} (u : i ⟶ i'),
      SchemeTorsor.MapOver (memberMap u) (P i) (P i'), ∀ {i i'} (u : i ⟶ i'),
        (ν u).hom ≫ (π i').hom = (π i).hom ≫ (D.map (ju u)).map.hom :=
    ⟨fun {i i'} u ↦ (π i').lift ((π i).comp (D.map (ju u)).map) _ (hju u),
      fun u ↦ SchemeTorsor.MapOver.lift_hom_fst _ _ _ _⟩
  obtain ⟨Q, e, he⟩ := SchemeTorsor.exists_descended (productSieve_mem C hR) P ν
    (fun i ↦ by
      apply (π i).isPullback.hom_ext
      · rw [hν, show ju (𝟙 i) = 𝟙 (jj i) from ObjectProperty.hom_ext _ (Over.OverMorphism.ext
          (Over.OverMorphism.ext rfl)), D.map_id]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      · rw [(ν (𝟙 i)).isPullback.w, show memberMap (𝟙 i) = 𝟙 (member i) from
          Over.OverMorphism.ext rfl, Category.comp_id, Category.id_comp])
    (fun {i i' i''} u u' ↦ by
      apply (π i'').isPullback.hom_ext
      · rw [hν, Category.assoc, hν, reassoc_of% hν u,
          show ju (u ≫ u') = ju u ≫ ju u' from ObjectProperty.hom_ext _ (Over.OverMorphism.ext
            (Over.OverMorphism.ext rfl)), D.map_comp, comp_hom]
      · rw [(ν (u ≫ u')).isPullback.w, Category.assoc, (ν u').isPullback.w,
          reassoc_of% (ν u).isPullback.w, show memberMap (u ≫ u') = memberMap u ≫ memberMap u' from
            Over.OverMorphism.ext rfl])
  let ii (j : R.arrows.category) : (productSieve C R).arrows.category :=
    obj (C ◁ j.obj.hom).left (whiskerLeft_mem j.property)
  let ι (j : R.arrows.category) : C ⊗ j.obj.left ≅ member (ii j) := productIso j.property
  have hι : ∀ j, (ι j).hom ≫ memberι (ii j) = C ◁ j.obj.hom :=
    fun j ↦ productIso_hom_memberι j.property
  let uj (j : R.arrows.category) : jj (ii j) ⟶ j :=
    ObjectProperty.homMk (Over.homMk ((ι j).inv ≫ snd C j.obj.left) (by
      change ((ι j).inv ≫ snd C j.obj.left) ≫ j.obj.hom = memberι (ii j) ≫ snd C S
      rw [Category.assoc, ← whiskerLeft_snd C j.obj.hom, ← hι, Category.assoc,
        Iso.inv_hom_id_assoc]))
  let T (j : R.arrows.category) := (π (ii j)).comp (D.map (uj j)).map
  have hT : ∀ j, κ (ii j) ≫ C ◁ (D.map (uj j)).base =
      (ι j).inv ≫ C ◁ eqToHom (hobj j).symm := fun j ↦ by
    simp only [κ, hmap, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [show (uj j).hom.left = (ι j).inv ≫ snd C j.obj.left from rfl,
      MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
      memberSection_productIso_inv_snd j.property]
  let back (j : R.arrows.category) := (T j).lift (SchemeTorsor.MapOver.idMap (D.obj j).torsor rfl)
    (C ◁ eqToHom (hobj j) ≫ (ι j).hom) (by
      rw [hT, Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp]
      simp)
  have hback : ∀ j, (back j).hom ≫ (T j).hom = 𝟙 _ := fun j ↦
    SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  let φ (j : R.arrows.category) : D.obj j ⟶ ⟨S, Q⟩ :=
    { base := eqToHom (hobj j) ≫ j.obj.hom
      map := (back j).compOver (e (ii j)) (by
        rw [Category.assoc, hι, ← MonoidalCategory.whiskerLeft_comp]) }
  refine ⟨⟨S, Q⟩, rfl, φ, fun j ↦ ?_,
    fun _ ↦ Functor.IsFiberedInGroupoids.isStronglyCartesian (p := toBase) _, fun {j j'} v ↦ ?_⟩
  · show eqToHom _ ≫ j.obj.hom = eqToHom _ ≫ j.obj.hom ≫ eqToHom _
    exact congrArg _ (Category.comp_id _).symm
  · refine Hom.ext' (by
      show (D.map v).base ≫ eqToHom (hobj j') ≫ j'.obj.hom = eqToHom (hobj j) ≫ j.obj.hom
      simp [hmap]) ?_
    let v' : ii j ⟶ ii j' := homMk (C ◁ v.hom.left).left (by
      change (C ◁ v.hom.left).left ≫ (C ◁ j'.obj.hom).left = (C ◁ j.obj.hom).left
      rw [← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp, Over.w v.hom])
    have hv' : (ι j).hom ≫ memberMap v' = C ◁ v.hom.left ≫ (ι j').hom :=
      Over.OverMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    have huv : ju v' ≫ uj j' = uj j ≫ v := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by
      change memberMap v' ≫ (ι j').inv ≫ snd C j'.obj.left =
        ((ι j).inv ≫ snd C j.obj.left) ≫ v.hom.left
      rw [← cancel_epi (ι j).hom, reassoc_of% hv', Iso.hom_inv_id_assoc, Category.assoc,
        Iso.hom_inv_id_assoc, whiskerLeft_snd]))
    have key : (D.map v).map.hom ≫ (back j').hom = (back j).hom ≫ (ν v').hom := by
      apply (T j').isPullback.hom_ext
      · rw [Category.assoc, hback, Category.comp_id, Category.assoc]
        show _ = _ ≫ _ ≫ (π (ii j')).hom ≫ (D.map (uj j')).map.hom
        rw [reassoc_of% hν v', ← comp_hom, ← D.map_comp, huv, D.map_comp, comp_hom]
        exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (hback j).symm).trans
          ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))))
      · rw [Category.assoc, Category.assoc, (back j').isPullback.w, (ν v').isPullback.w,
          reassoc_of% (D.map v).map.isPullback.w, reassoc_of% (back j).isPullback.w, hv', hmap]
        simp
    show (D.map v).map.hom ≫ (back j').hom ≫ (e (ii j')).hom = (back j).hom ≫ (e (ii j)).hom
    rw [reassoc_of% key, he]

/-- Families of torsors under an affine group descend along étale covering sieves. -/
theorem gluesObj [IsAffineHom G.hom] :
    (toBase : Bun C G ⥤ Over B).GluesObj (Scheme.etaleTopology.over B) :=
  fun _ R hR ↦ gluesObj_fppf R (etaleTopology_le_fppfTopology _ hR)

/-- **Bundles under an affine group form a stack for the étale topology.** -/
theorem isStackInGroupoids [IsAffineHom G.hom] :
    (toBase : Bun C G ⥤ Over B).IsStackInGroupoids (Scheme.etaleTopology.over B) :=
  Functor.isStackInGroupoids_of_descent gluesHom gluesObj

end ClassicalLanglands.Bun
