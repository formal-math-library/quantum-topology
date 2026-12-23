import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.Parts

/-!
# Certificate for weight 4, part 1

Windows that exclude a vertex of least weight 4, with the reasons for their successors, each
list checked by the kernel.
-/

namespace Cluster.Quiv.Certificate

/-- Lines 1 to 18 of the certificate for weight 4. -/
def lines4_0 : List Line := [
  ⟨6, 19342813113834066795368720,
    1188368, 590295810616403689472, .around 5, [
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .part 8 6 270419, .part 8 6 270419, .part 8 10 132149, .part 8 10 132149, .part 8 10 132149,
      .part 8 10 132149, .part 8 6 270419, .part 8 6 270419]⟩,
  ⟨6, 19342813113834066795368720,
    1188368, 257698037760, .between 2 5, [
      .earlier 0 0 5517840 false, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .part 8 6 213074, .part 8 6 274514, .part 8 6 213074, .part 8 6 274514,
      .part 8 10 262949, .part 8 10 197669, .part 8 10 262949, .part 8 10 197669, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 11 5 12354,
      .part 8 10 262949, .part 8 10 197669, .part 8 8 4131, .part 10 4 12324, .part 8 6 213074,
      .part 8 6 274514, .part 8 8 4146, .part 11 5 12354, .part 8 10 262949, .part 8 10 197669,
      .part 8 8 4131, .part 10 4 12324, .part 8 6 213074, .part 8 6 274514]⟩,
  ⟨6, 19342813113834066795368720,
    1188368, 120259084288, .between 1 5, [
      .earlier 0 1 5517840 false, .part 3 6 21, .small 0 1, .part 3 6 21, .small 0 1, .small 0 1,
      .part 3 6 21, .part 3 6 21, .small 0 1]⟩,
  ⟨6, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393391055120,
    1188368, 590295810616403689472, .around 5, [
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .part 8 6 270419, .part 8 6 270419, .part 8 10 132149, .part 8 10 132149, .part 8 10 132149,
      .part 8 10 132149, .part 8 6 270419, .part 8 6 270419]⟩,
  ⟨6, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393391055120,
    1188368, 257698037760, .between 2 5, [
      .earlier 0 3 5517840 false, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .part 8 6 213074, .part 8 6 274514, .part 8 6 213074, .part 8 6 274514,
      .part 8 10 262949, .part 8 10 197669, .part 8 10 262949, .part 8 10 197669, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 11 5 12354,
      .part 8 10 262949, .part 8 10 197669, .part 8 8 4131, .part 10 4 12324, .part 8 6 213074,
      .part 8 6 274514, .part 8 8 4146, .part 11 5 12354, .part 8 10 262949, .part 8 10 197669,
      .part 8 8 4131, .part 10 4 12324, .part 8 6 213074, .part 8 6 274514]⟩,
  ⟨6, 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393391055120,
    1188368, 120259084288, .between 1 5, [
      .earlier 0 4 5517840 false, .small 0 1, .part 5 0 81, .small 0 1, .part 5 0 81, .part 5 0 81,
      .small 0 1, .small 0 1, .part 5 0 81]⟩,
  ⟨7, 630432099142347503312339486469666739957764923435897093015128448860489948169570790452567142672627557406632460354130192,
    17965584, 3802951801717705872875542544384, .between 4 5, [
      .part 12 8 4399125, .part 8 10 197653, .part 9 8 200788, .part 8 10 197653,
      .part 8 10 197653, .part 9 8 200788, .part 9 8 200788, .part 9 8 200788, .part 9 8 200788,
      .part 8 10 197653, .part 8 10 197653, .part 8 10 197653, .part 8 10 197653, .part 9 8 200788,
      .part 9 8 200788]⟩,
  ⟨7, 630432099142347503312339486469666739957764923435897093015128448860489948169570790452567142672627557406632460354130192,
    17965584, 1267650601261247069882136133632, .between 3 5, [
      .earlier 0 6 106181136 false, .part 8 10 262933, .part 9 8 266323, .part 8 10 262933,
      .part 8 10 262933, .part 9 8 266323, .part 9 8 266323, .part 9 8 266323, .part 9 8 266323,
      .part 8 10 262933, .part 8 10 262933, .part 8 10 262933, .part 8 10 262933, .part 9 8 266323,
      .part 9 8 266323]⟩,
  ⟨7, 630432099142347503312339486469666739957764923435897093015128448860489948169570790452567142672627557406632460354130192,
    17965584, 1267650600670951259523430481920, .between 2 5, [
      .earlier 0 7 106181136 false, .part 8 10 262677, .part 9 8 266322, .part 8 10 262677,
      .part 8 10 262677, .part 9 8 266322, .part 9 8 266322, .part 9 8 266322, .part 9 8 266322,
      .part 8 10 262677, .part 8 10 262677, .part 8 10 262677, .part 8 10 262677, .part 9 8 266322,
      .part 9 8 266322]⟩,
  ⟨7, 630432099142347503312339486469666739957764923435897093015128448860489948169570790452567142672627557406632460354130192,
    17965584, 1267650600670951259385991528448, .between 1 5, [
      .earlier 0 8 106181136 false, .part 3 6 21, .small 0 1, .part 3 6 21, .part 3 6 21,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .part 3 6 21, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .small 0 1, .small 0 1]⟩,
  ⟨7, 630432099142347503312339486469666739957764923435897093426504588190791458708313086091904768918311523815027426191282448,
    17895952, 442721857889288323072, .between 3 4, [
      .part 8 8 8244, .part 6 3 52, .small 0 3, .part 6 3 52, .part 6 3 52, .part 6 3 52,
      .part 9 8 143444, .part 9 8 143460, .small 0 3, .part 9 8 143444, .part 9 8 143460,
      .small 0 3, .part 6 3 52, .part 6 3 52, .part 6 3 52, .part 6 3 52, .part 6 3 52,
      .part 6 3 52, .part 9 8 143444, .part 9 8 143460, .small 0 3]⟩,
  ⟨8, 2977131414714805823690660749208408920215827352861724472735643896378999555917294907708571841460793302457207533297183132162041318980332884240,
    286331408, 442721857889288323072, .between 3 4, [
      .part 8 8 8244, .part 6 3 52, .small 0 3, .part 6 3 52, .part 6 3 52, .part 6 3 52,
      .part 6 3 52, .part 9 8 143444, .part 9 8 143460, .small 0 3, .small 0 3, .part 9 8 143444,
      .part 9 8 143460, .small 0 3, .small 0 3, .part 6 3 52, .part 6 3 52, .part 6 3 52,
      .part 6 3 52, .part 6 3 52, .part 6 3 52, .part 6 3 52, .part 6 3 52, .part 9 8 143444,
      .part 9 8 143460, .small 0 3, .small 0 3]⟩,
  ⟨7, 630432099142347503312339486469666739957764923435897093015128448860489948169570790452567142672627557406632460354130192,
    17965584, 442721857889288323072, .between 3 4, [
      .earlier 0 9 106181136 false, .earlier 0 10 106181136 false, .earlier 0 10 106119696 false,
      .part 9 8 135251, .part 8 6 204897, .earlier 0 11 1985229328 false, .part 8 10 131861,
      .part 9 8 143457, .earlier 0 11 1985167888 false, .part 8 10 131861, .part 9 8 143457,
      .earlier 0 11 1985167888 false, .part 9 8 135251, .part 8 6 204897,
      .earlier 0 11 1985229328 false, .part 9 8 135251, .part 8 6 204897,
      .earlier 0 11 1985229328 false, .part 8 10 131861, .part 9 8 143457,
      .earlier 0 11 1985167888 false, .part 8 6 270419, .part 8 6 270435, .small 0 3,
      .part 8 6 270419, .part 8 6 270435, .small 0 3, .part 8 10 132149, .part 8 10 132150,
      .small 0 3, .part 8 10 132149, .part 8 10 132150, .small 0 3, .part 8 10 132149,
      .part 8 10 132149, .part 8 6 270419, .part 8 10 132150, .part 8 6 270419, .part 8 6 270435,
      .small 0 3, .part 8 10 132149, .part 8 10 132149, .part 8 6 270419, .part 8 10 132150,
      .part 8 6 270419, .part 8 6 270435, .small 0 3]⟩,
  ⟨7, 630432099142347503312339486469666739957764923435897093015128448860489948191871535651097765814163275679280821860110608,
    17899792, 147573952709935497216, .between 2 4, [
      .part 8 8 4132, .part 6 3 36, .small 0 2, .part 6 3 36, .part 6 3 36, .part 6 3 36,
      .part 9 8 204884, .part 9 8 204900, .small 0 2, .part 9 8 204884, .part 9 8 204900,
      .small 0 2, .part 6 3 36, .part 6 3 36, .part 6 3 36, .part 6 3 36, .part 6 3 36,
      .part 6 3 36, .part 9 8 204884, .part 9 8 204900, .small 0 2]⟩,
  ⟨7, 630432099142347503312339486469666739987407698280650039043562621022714052580007906526971127066728698912658221541953808,
    17899792, 147573952709935497216, .between 2 4, [
      .part 8 8 4162, .small 0 2, .part 6 3 66, .part 9 8 213074, .part 9 8 213090, .small 0 2,
      .part 6 3 66, .part 6 3 66, .part 6 3 66, .part 6 3 66, .part 6 3 66, .part 6 3 66,
      .part 9 8 213074, .part 9 8 213090, .small 0 2, .part 9 8 213074, .part 9 8 213090,
      .small 0 2, .part 6 3 66, .part 6 3 66, .part 6 3 66]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423121254721531525344689561435505996667905209424769153438643326016860649132702122121433360,
    286335248, 147573952709935497216, .between 2 4, [
      .part 8 8 4132, .part 6 3 36, .small 0 2, .part 6 3 36, .part 6 3 36, .part 6 3 36,
      .part 6 3 36, .part 9 8 204884, .part 9 8 204900, .small 0 2, .small 0 2, .part 9 8 204884,
      .part 9 8 204900, .small 0 2, .small 0 2, .part 6 3 36, .part 6 3 36, .part 6 3 36,
      .part 6 3 36, .part 6 3 36, .part 6 3 36, .part 6 3 36, .part 6 3 36, .part 9 8 204884,
      .part 9 8 204900, .small 0 2, .small 0 2]⟩,
  ⟨8, 47634102635436893179041115505847407510903552553490546065347729101200657035838689865726279413721132892829841019503057267795803999282927833360,
    286335248, 147573952709935497216, .between 2 4, [
      .part 8 8 4162, .small 0 2, .part 6 3 66, .part 9 8 213074, .part 9 8 213090, .small 0 2,
      .small 0 2, .part 6 3 66, .part 6 3 66, .part 6 3 66, .part 6 3 66, .part 6 3 66,
      .part 6 3 66, .part 6 3 66, .part 6 3 66, .part 9 8 213074, .part 9 8 213090, .small 0 2,
      .small 0 2, .part 9 8 213074, .part 9 8 213090, .small 0 2, .small 0 2, .part 6 3 66,
      .part 6 3 66, .part 6 3 66, .part 6 3 66]⟩,
  ⟨7, 630432099142347503312339486469666739957764923435897093015128448860489948169570790452567142672627557406632460354130192,
    17965584, 147573952709935497216, .between 2 4, [
      .earlier 0 12 106181136 false, .earlier 0 13 106181136 false, .earlier 0 14 106181136 false,
      .part 9 8 200786, .part 8 6 143457, .earlier 0 15 1985229328 false, .part 8 10 197141,
      .part 9 8 204897, .earlier 0 16 1985229328 false, .part 8 10 197141, .part 9 8 204897,
      .earlier 0 16 1985229328 false, .part 9 8 200786, .part 8 6 143457,
      .earlier 0 15 1985229328 false, .part 9 8 200786, .part 8 6 143457,
      .earlier 0 15 1985229328 false, .part 8 10 197141, .part 9 8 204897,
      .earlier 0 16 1985229328 false, .part 8 6 274514, .part 8 6 274530, .small 0 2,
      .part 8 6 274514, .part 8 6 274530, .small 0 2, .part 8 10 197669, .part 8 10 197670,
      .small 0 2, .part 8 10 197669, .part 8 10 197670, .small 0 2, .part 8 10 197669,
      .part 8 10 197669, .part 8 6 274514, .part 8 10 197670, .part 8 6 274514, .part 8 6 274530,
      .small 0 2, .part 8 10 197669, .part 8 10 197669, .part 8 6 274514, .part 8 10 197670,
      .part 8 6 274514, .part 8 6 274530, .small 0 2]⟩]

/-- The windows up to chunk 0 of the certificate for weight 4. -/
def known4_0 : List (List State) := [] ++ [lines4_0.map Line.state]

/-- Chunk 0 of the certificate for weight 4 passes the check. -/
theorem check4_0 : chunkOK 4 parts [] [] lines4_0 = true := by
  decide +kernel

/-- Lines 19 to 38 of the certificate for weight 4. -/
def lines4_1 : List Line := [
  ⟨7, 630432099142347503312339486469666739957764923435897093015128448860489948170964587027475306618973539798672982948253968,
    17961232, 120259084288, .between 2 3, [
      .part 8 8 4131, .part 6 3 35, .small 0 2, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 8 7 8259, .part 9 8 270419, .part 9 8 270435, .small 0 2, .part 8 7 8259,
      .part 9 8 270419, .part 9 8 270435, .small 0 2, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 8 7 8259,
      .part 9 8 270419, .part 9 8 270435, .small 0 2]⟩,
  ⟨7, 630432099142347503312339486469666739987407698280650039454938760353015563120143998741216917258758647713093709973229840,
    17895696, 120259084288, .between 2 3, [
      .part 8 8 4131, .part 6 3 35, .part 8 7 12354, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .small 0 2, .part 8 7 12354, .part 8 7 12354, .part 8 7 12354, .small 0 2,
      .part 8 7 12354, .part 8 7 12354, .part 8 7 12354, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .small 0 2,
      .part 8 7 12354, .part 8 7 12354, .part 8 7 12354]⟩,
  ⟨7, 630432099142347503859152167665419721050890480215302440935439035868617225897283968859365576349760983138870730598453520,
    16912656, 120259084288, .between 2 3, [
      .part 8 8 4131, .part 6 3 35, .part 9 8 274514, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 8 7 8259, .part 9 8 274514, .part 9 8 274514, .part 8 7 8259, .part 9 8 274514,
      .part 9 8 274514, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 8 7 8259, .part 9 8 274514, .part 9 8 274514]⟩,
  ⟨7, 10717345685419334181655773752106431874058178176675051545322183228904581419592278187219959786764607344394281002777776400,
    1184016, 120259084288, .between 2 3, [
      .part 8 8 4131, .part 6 3 35, .part 9 8 274530, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 8 7 8259, .part 9 8 270419, .part 9 8 274530, .part 8 7 8259, .part 9 8 270419,
      .part 9 8 274530, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 8 7 8259, .part 9 8 270419, .part 9 8 274530]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423090172019255913679556535041663517280386097582880309309597940144641499569311068849246480,
    286396688, 120259084288, .between 2 3, [
      .part 8 8 4131, .part 6 3 35, .small 0 2, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 6 3 35, .part 8 7 8259, .part 9 8 270419, .part 9 8 270435, .small 0 2,
      .small 0 2, .part 8 7 8259, .part 9 8 270419, .part 9 8 270435, .small 0 2, .small 0 2,
      .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 8 7 8259, .part 9 8 270419,
      .part 9 8 270435, .small 0 2, .small 0 2]⟩,
  ⟨7, 630432099142347503312339486469666739957764923435897093015128448860489948169570790452567142672627557406632460354130192,
    17965584, 120259084288, .between 2 3, [
      .earlier 0 17 106181136 false, .earlier 1 0 106181136 false, .earlier 1 0 106177296 false,
      .earlier 1 1 106181136 false, .earlier 1 2 106181136 false, .earlier 1 3 106181136 false,
      .earlier 1 4 1985229328 false, .earlier 1 1 106119696 false, .earlier 1 2 106177296 false,
      .earlier 1 3 106177296 false, .earlier 1 4 1985225488 false, .earlier 1 1 106119696 false,
      .earlier 1 2 106177296 false, .earlier 1 3 106177296 false, .earlier 1 4 1985225488 false,
      .earlier 1 1 106181136 false, .earlier 1 2 106181136 false, .earlier 1 3 106181136 false,
      .earlier 1 4 1985229328 false, .earlier 1 1 106181136 false, .earlier 1 2 106181136 false,
      .earlier 1 3 106181136 false, .earlier 1 4 1985229328 false, .earlier 1 1 106119696 false,
      .earlier 1 2 106177296 false, .earlier 1 3 106177296 false, .earlier 1 4 1985225488 false,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 11 5 12354, .part 8 6 213074,
      .part 8 6 213090, .small 0 2, .part 8 8 4146, .part 11 5 12354, .part 8 6 213074,
      .part 8 6 213090, .small 0 2, .part 8 8 4146, .part 8 8 4146, .part 8 8 4131,
      .part 10 4 12324, .part 8 10 262949, .part 8 10 262950, .small 0 2, .part 8 8 4131,
      .part 10 4 12324, .part 8 10 262949, .part 8 10 262950, .small 0 2, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 10 4 12324, .part 10 4 12324, .part 10 4 12324,
      .part 11 5 12354, .part 8 10 262949, .part 8 10 262949, .part 11 5 12354, .part 8 6 213074,
      .part 8 10 262950, .part 11 5 12354, .part 8 6 213074, .part 8 6 213090, .small 0 2,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 10 4 12324, .part 10 4 12324, .part 10 4 12324, .part 11 5 12354,
      .part 8 10 262949, .part 8 10 262949, .part 11 5 12354, .part 8 6 213074, .part 8 10 262950,
      .part 11 5 12354, .part 8 6 213074, .part 8 6 213090, .small 0 2]⟩,
  ⟨5, 69904,
    139808, 120259084288, .around 1, [
      .small 0 1, .earlier 0 2 5517840 false, .earlier 0 5 5517840 false,
      .earlier 1 5 106181136 false, .earlier 1 5 90452496 false, .earlier 1 5 106181136 false]⟩,
  ⟨5, 1208925819614629174776080,
    74256, 120259084288, .between 2 4, [
      .part 8 8 8212, .part 10 4 8212, .part 8 7 4162, .part 10 4 8212, .part 10 4 8212,
      .part 8 7 4162, .part 8 7 4162, .part 8 7 4162, .part 8 7 4162, .part 10 4 8212,
      .part 10 4 8212, .part 10 4 8212, .part 10 4 8212, .part 8 7 4162, .part 8 7 4162,
      .part 11 5 12354, .part 11 5 12354, .part 10 4 12324, .part 10 4 12324, .part 10 4 12324,
      .part 11 5 12354, .part 10 4 12324, .part 11 5 12354]⟩,
  ⟨5, 1208925819614629174776080,
    74256, 51539607552, .between 1 4, [
      .earlier 1 7 274960 false, .part 6 3 20, .small 0 1, .part 6 3 20, .small 0 1, .small 0 1,
      .part 6 3 20, .part 6 3 20, .small 0 1]⟩,
  ⟨5, 1852673427797059126777135760139006525652319754650249024631321344126610074308880,
    74256, 120259084288, .between 2 4, [
      .part 8 8 8257, .part 8 7 8257, .part 11 5 8257, .part 8 7 8257, .part 8 7 8257,
      .part 11 5 8257, .part 11 5 8257, .part 11 5 8257, .part 11 5 8257, .part 8 7 8257,
      .part 8 7 8257, .part 8 7 8257, .part 8 7 8257, .part 11 5 8257, .part 11 5 8257,
      .part 11 5 12354, .part 11 5 12354, .part 10 4 12324, .part 10 4 12324, .part 10 4 12324,
      .part 11 5 12354, .part 10 4 12324, .part 11 5 12354]⟩,
  ⟨5, 1852673427797059126777135760139006525652319754650249024631321344126610074308880,
    74256, 51539607552, .between 1 4, [
      .earlier 1 9 274960 false, .small 0 1, .part 6 3 65, .small 0 1, .part 6 3 65, .part 6 3 65,
      .small 0 1, .small 0 1, .part 6 3 65]⟩,
  ⟨6, 34175792574734682735126111406779766300012448827638109469580106483875593851974783301499847891292432,
    1122832, 120259084288, .between 2 4, [
      .part 8 8 8212, .part 10 4 8212, .part 8 7 4162, .part 10 4 8212, .part 10 4 8212,
      .part 10 4 8212, .part 8 7 4162, .part 8 7 4162, .part 8 7 4162, .part 8 7 4162,
      .part 8 7 4162, .part 8 7 4162, .part 10 4 8212, .part 10 4 8212, .part 10 4 8212,
      .part 10 4 8212, .part 10 4 8212, .part 10 4 8212, .part 8 7 4162, .part 8 7 4162,
      .part 8 7 4162, .part 11 5 12354, .part 11 5 12354, .part 10 4 12324, .part 10 4 12324,
      .part 10 4 12324, .part 10 4 12324, .part 11 5 12354, .part 11 5 12354, .part 10 4 12324,
      .part 10 4 12324, .part 11 5 12354, .part 11 5 12354]⟩,
  ⟨6, 34175792574734682735126111406779766300012448827638109469580106483875593851974783301499847891292432,
    1122832, 51539607552, .between 1 4, [
      .earlier 1 11 5517840 false, .part 6 3 20, .small 0 1, .part 6 3 20, .part 6 3 20,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .part 6 3 20, .part 6 3 20, .part 6 3 20,
      .part 6 3 20, .small 0 1, .small 0 1]⟩,
  ⟨6, 139984046386112763159841995208955564441729620712925734937774971129991642197804033220762804006345052432,
    1122832, 120259084288, .between 2 4, [
      .part 8 8 8257, .part 8 7 8257, .part 11 5 8257, .part 8 7 8257, .part 8 7 8257,
      .part 8 7 8257, .part 11 5 8257, .part 11 5 8257, .part 11 5 8257, .part 11 5 8257,
      .part 11 5 8257, .part 11 5 8257, .part 8 7 8257, .part 8 7 8257, .part 8 7 8257,
      .part 8 7 8257, .part 8 7 8257, .part 8 7 8257, .part 11 5 8257, .part 11 5 8257,
      .part 11 5 8257, .part 11 5 12354, .part 11 5 12354, .part 10 4 12324, .part 10 4 12324,
      .part 10 4 12324, .part 10 4 12324, .part 11 5 12354, .part 11 5 12354, .part 10 4 12324,
      .part 10 4 12324, .part 11 5 12354, .part 11 5 12354]⟩,
  ⟨6, 139984046386112763159841995208955564441729620712925734937774971129991642197804033220762804006345052432,
    1122832, 51539607552, .between 1 4, [
      .earlier 1 13 5517840 false, .small 0 1, .part 6 3 65, .small 0 1, .small 0 1, .part 6 3 65,
      .part 6 3 65, .part 6 3 65, .part 6 3 65, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .part 6 3 65, .part 6 3 65]⟩,
  ⟨5, 69904,
    139808, 51539607552, .between 1 4, [
      .earlier 1 6 274960 false, .earlier 1 8 274960 false, .earlier 1 10 274960 false,
      .earlier 1 12 5517840 false, .earlier 1 14 5517840 false, .earlier 1 14 5517840 false,
      .earlier 1 12 5517840 false, .earlier 1 12 5517840 false, .earlier 1 14 5517840 false,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1]⟩,
  ⟨5, 75557863725914323489040,
    135696, 51539607552, .between 2 3, [
      .part 8 8 8211, .part 10 4 8211, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211,
      .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 8 7 4146, .part 8 7 4146,
      .part 8 7 4146, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211,
      .part 8 7 4146, .part 10 4 8211, .part 8 7 4146]⟩,
  ⟨5, 75557863725914323489040,
    135696, 17179869184, .between 1 3, [
      .earlier 1 16 274960 false, .part 6 3 19, .small 0 1, .part 6 3 19, .part 6 3 19,
      .part 8 7 4163, .small 0 1, .part 8 7 4163, .small 0 1, .part 6 3 19, .part 6 3 19,
      .part 6 3 19, .part 6 3 19, .part 8 7 4163, .small 0 1]⟩,
  ⟨5, 100433627766186892221372630771322662657637687111424552276240,
    135696, 51539607552, .between 2 3, [
      .part 8 8 8241, .part 8 7 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241,
      .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 8 7 8241,
      .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241,
      .part 11 5 8241, .part 8 7 8241, .part 11 5 8241]⟩,
  ⟨5, 100433627766186892221372630771322662657637687111424552276240,
    135696, 17179869184, .between 1 3, [
      .earlier 1 18 274960 false, .small 0 1, .part 6 3 49, .part 8 7 12353, .small 0 1,
      .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 8 7 12353, .small 0 1,
      .part 8 7 12353, .small 0 1, .part 6 3 49, .part 6 3 49]⟩]

/-- The windows up to chunk 1 of the certificate for weight 4. -/
def known4_1 : List (List State) := known4_0 ++ [lines4_1.map Line.state]

/-- Chunk 1 of the certificate for weight 4 passes the check. -/
theorem check4_1 : chunkOK 4 parts known4_0 [] lines4_1 = true := by
  decide +kernel

/-- Lines 39 to 56 of the certificate for weight 4. -/
def lines4_2 : List Line := [
  ⟨5, 1852673427797059538153275090440517064394615393987875270390845616247490234880272,
    70160, 17179869184, .around 3, [
      .part 8 8 8211, .part 8 7 12353, .part 8 7 4146, .part 8 8 8211, .part 8 8 8211,
      .part 6 3 19, .part 10 4 8211, .part 8 8 8211, .part 8 8 8211, .small 0 1, .part 8 7 12353,
      .part 8 7 4146, .part 8 7 4146, .part 6 3 19, .part 10 4 8211, .part 8 8 8211, .part 6 3 19,
      .part 10 4 8211, .part 8 8 8211, .part 8 8 8211, .part 6 3 19, .part 6 3 19, .part 10 4 8211,
      .part 10 4 8211, .small 0 1, .part 8 7 4146, .part 8 8 8211, .part 8 7 12353, .part 8 7 4146,
      .part 8 8 8211, .part 8 8 8211, .small 0 1, .part 8 7 12353, .part 8 7 4146, .part 8 7 4146,
      .part 6 3 19, .part 10 4 8211, .part 8 8 8211, .part 6 3 19, .part 10 4 8211, .part 8 8 8211,
      .part 8 8 8211]⟩,
  ⟨6, 34175792574734561318320347298712840415661501642530612939029395954557535543509269198412761108910352,
    1184272, 51539607552, .between 2 3, [
      .part 8 8 8211, .part 10 4 8211, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146,
      .part 8 7 4146, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 8 7 4146, .part 8 7 4146,
      .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 8 7 4146, .part 8 7 4146, .part 10 4 8211,
      .part 10 4 8211, .part 8 7 4146, .part 8 7 4146]⟩,
  ⟨6, 34175792574734561318320347298712840415661501642530612939029395954557535543509269198412761108910352,
    1184272, 17179869184, .between 1 3, [
      .earlier 2 1 5517840 false, .part 6 3 19, .small 0 1, .part 6 3 19, .part 6 3 19,
      .part 6 3 19, .part 8 7 4163, .small 0 1, .small 0 1, .part 8 7 4163, .small 0 1, .small 0 1,
      .part 6 3 19, .part 6 3 19, .part 6 3 19, .part 6 3 19, .part 6 3 19, .part 6 3 19,
      .part 8 7 4163, .small 0 1, .small 0 1]⟩,
  ⟨6, 8749002899132047697490008908470485461412778157200615932595303798270583319479504143694998199439790352,
    1184272, 51539607552, .between 2 3, [
      .part 8 8 8241, .part 8 7 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241,
      .part 8 7 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241,
      .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241,
      .part 8 7 8241, .part 8 7 8241, .part 11 5 8241, .part 11 5 8241, .part 8 7 8241,
      .part 8 7 8241, .part 11 5 8241, .part 11 5 8241]⟩,
  ⟨6, 8749002899132047697490008908470485461412778157200615932595303798270583319479504143694998199439790352,
    1184272, 17179869184, .between 1 3, [
      .earlier 2 3 5517840 false, .small 0 1, .part 6 3 49, .part 8 7 12353, .small 0 1,
      .small 0 1, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49,
      .part 6 3 49, .part 8 7 12353, .small 0 1, .small 0 1, .part 8 7 12353, .small 0 1,
      .small 0 1, .part 6 3 49, .part 6 3 49, .part 6 3 49]⟩,
  ⟨5, 69904,
    139808, 17179869184, .between 1 3, [
      .earlier 1 15 274960 false, .earlier 1 17 274960 false, .earlier 1 19 274960 false,
      .earlier 2 0 274960 false, .earlier 2 2 5517840 false, .earlier 2 0 213520 false,
      .earlier 2 4 5517840 false, .earlier 2 0 213520 false, .earlier 2 4 5517840 false,
      .earlier 2 0 274960 false, .earlier 2 2 5517840 false, .earlier 2 0 274960 false,
      .earlier 2 2 5517840 false, .earlier 2 0 213520 false, .earlier 2 4 5517840 false,
      .part 8 8 8211, .part 8 8 8211, .part 11 5 16433, .part 11 5 12353, .small 0 1,
      .part 11 5 16433, .part 11 5 12353, .small 0 1, .part 8 8 8241, .part 8 8 8241,
      .part 10 4 16403, .part 10 4 12308, .small 0 1, .part 10 4 16403, .part 10 4 12308,
      .small 0 1, .part 8 8 8241, .part 8 8 8241, .part 8 8 8211, .part 8 8 8211, .part 10 4 16403,
      .part 11 5 16433, .part 10 4 12308, .part 11 5 12353, .small 0 1, .part 10 4 16403,
      .part 11 5 16433, .part 10 4 12308, .part 11 5 12353, .small 0 1]⟩,
  ⟨5, 1852673427797059538153275090440517064394615393987875270395567982730359880093968,
    69888, 17179869184, .between 2 3, [
      .part 11 5 12306, .part 11 6 291, .part 11 6 306, .part 11 6 291, .part 11 6 291,
      .part 11 6 306, .part 11 6 306, .part 11 6 306, .part 11 6 306, .part 11 6 291,
      .part 11 6 291, .part 11 6 291, .part 11 6 291, .part 11 6 306, .part 11 6 306]⟩,
  ⟨6, 34175792574734561318320347298712840415661501642530612939029395954557535543513991564895630754124048,
    1184000, 17179869184, .between 2 3, [
      .part 11 5 12306, .part 11 6 291, .part 11 6 306, .part 11 6 291, .part 11 6 291,
      .part 11 6 291, .part 11 6 306, .part 11 6 306, .part 11 6 306, .part 11 6 306,
      .part 11 6 306, .part 11 6 306, .part 11 6 291, .part 11 6 291, .part 11 6 291,
      .part 11 6 291, .part 11 6 291, .part 11 6 291, .part 11 6 306, .part 11 6 306,
      .part 11 6 306]⟩,
  ⟨6, 8749002899132047697490008908470485461412778157200615932595303798270583319479508866061481069085004048,
    1184000, 17179869184, .between 2 3, [
      .part 8 7 12306, .part 11 7 8241, .part 11 6 786, .part 11 7 8241, .part 11 7 8241,
      .part 11 7 8241, .part 11 6 786, .part 11 6 786, .part 11 6 786, .part 11 6 786,
      .part 11 6 786, .part 11 6 786, .part 11 7 8241, .part 11 7 8241, .part 11 7 8241,
      .part 11 7 8241, .part 11 7 8241, .part 11 7 8241, .part 11 6 786, .part 11 6 786,
      .part 11 6 786]⟩,
  ⟨5, 4722366482869645283600,
    139536, 17179869184, .between 1 3, [
      .earlier 1 16 271120 false, .small 0 1, .small 0 1, .earlier 2 6 274960 false,
      .earlier 2 7 5517840 false, .earlier 2 6 213520 false, .earlier 2 8 5517840 false,
      .earlier 2 6 213520 false, .earlier 2 8 5517840 false, .earlier 2 6 274960 false,
      .earlier 2 7 5517840 false, .earlier 2 6 274960 false, .earlier 2 7 5517840 false,
      .earlier 2 6 213520 false, .earlier 2 8 5517840 false, .part 11 5 12306, .part 11 5 12306,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 11 5 12306,
      .part 11 5 12306]⟩,
  ⟨5, 4722366482869645283600,
    139536, 0, .between 1 2, [
      .earlier 2 9 274960 false, .part 6 3 18, .small 0 1, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 8 7 4146, .part 8 7 4162, .small 0 1, .part 8 7 4146, .part 8 7 4162,
      .small 0 1, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 8 7 4146, .part 8 7 4162, .small 0 1, .part 6 3 18, .part 6 3 18,
      .part 8 7 4146, .part 8 7 4146]⟩,
  ⟨5, 100433627766186893615169205679486609008342445634816791613712,
    135440, 17179869184, .around 3, [
      .part 11 7 8241, .part 6 3 49, .part 8 7 12306, .part 11 7 8241, .part 11 7 8241,
      .part 8 7 4131, .part 6 3 35, .part 11 7 8241, .part 11 7 8241, .part 6 3 49, .part 6 3 49,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 4131, .part 6 3 35, .part 11 7 8241,
      .part 8 7 4131, .part 6 3 35, .part 11 7 8241, .part 11 7 8241, .part 8 7 4131,
      .part 8 7 4131, .part 6 3 35, .part 6 3 35, .part 6 3 49, .part 8 7 12306, .part 11 7 8241,
      .part 6 3 49, .part 8 7 12306, .part 11 7 8241, .part 11 7 8241, .part 6 3 49, .part 6 3 49,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 4131, .part 6 3 35, .part 11 7 8241,
      .part 8 7 4131, .part 6 3 35, .part 11 7 8241, .part 11 7 8241]⟩,
  ⟨5, 100433627766186893615169205679486609008342445634816791613712,
    135440, 0, .between 1 2, [
      .earlier 2 11 274960 false, .part 6 3 18, .part 8 7 8241, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .small 0 1, .part 8 7 8241, .part 8 7 8241, .small 0 1, .part 8 7 8241,
      .part 8 7 8241, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .small 0 1, .part 8 7 8241, .part 8 7 8241]⟩,
  ⟨6, 34175792574734561318320347298712833833643272357706444675964588901645485877066463529224047131955472,
    1188112, 2535301201046754613541090623488, .between 2 3, [
      .part 8 8 12306, .part 8 7 4131, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131,
      .part 10 4 12306, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306, .part 8 7 4131,
      .part 8 7 4131, .part 8 7 4131, .part 8 7 4131, .part 10 4 12306, .part 10 4 12306,
      .part 8 7 4131, .part 8 7 4131, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306,
      .part 10 4 12306, .part 8 7 4131, .part 8 7 4131]⟩,
  ⟨6, 34175792574734561318320347298712833833643272357706444675964588901645485877066463529224047131955472,
    1188112, 2535301201046754613506730885120, .between 1 3, [
      .earlier 2 13 5517840 false, .part 2 2 20499, .part 4 3 20529, .part 2 2 20499,
      .part 2 2 20499, .part 4 3 20529, .part 4 3 20529, .part 4 3 20529, .part 4 3 20529,
      .part 2 2 20499, .part 2 2 20499, .part 2 2 20499, .part 2 2 20499, .part 4 3 20529,
      .part 4 3 20529, .part 11 5 12306, .part 11 5 12306, .part 8 7 12306, .part 8 7 12306,
      .part 8 7 12306, .part 8 7 12306, .part 11 5 12306, .part 11 5 12306]⟩,
  ⟨6, 140018222178687497721632747280342527359473451833403712215112153986558503204873687276464799009007014160,
    69904, 590295810513324474368, .around 3, [
      .part 8 8 12306, .part 8 7 12306, .part 10 4 12306, .part 8 8 12306, .part 8 8 12306,
      .part 11 5 12306, .part 8 7 4131, .part 8 8 12306, .part 8 8 12306, .part 8 7 12306,
      .part 8 7 12306, .part 10 4 12306, .part 10 4 12306, .part 11 5 12306, .part 8 7 4131,
      .part 8 8 12306, .part 11 5 12306, .part 8 7 4131, .part 8 8 12306, .part 8 8 12306,
      .part 11 5 12306, .part 11 5 12306, .part 8 7 4131, .part 8 7 4131, .part 8 7 12306,
      .part 10 4 12306, .part 8 8 12306, .part 8 7 12306, .part 10 4 12306, .part 8 8 12306,
      .part 8 8 12306, .part 8 7 12306, .part 8 7 12306, .part 10 4 12306, .part 10 4 12306,
      .part 11 5 12306, .part 8 7 4131, .part 8 8 12306, .part 11 5 12306, .part 8 7 4131,
      .part 8 8 12306, .part 8 8 12306]⟩,
  ⟨7, 161390617380431822689444998887630345626001421494233632338659827039825565389174031404153820968391750484847384094536962320,
    16912656, 590295810547684212736, .between 2 3, [
      .part 8 8 12306, .part 8 7 4131, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131,
      .part 8 7 4131, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306,
      .part 10 4 12306, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131, .part 8 7 4131,
      .part 8 7 4131, .part 8 7 4131, .part 8 7 4131, .part 10 4 12306, .part 10 4 12306,
      .part 10 4 12306]⟩,
  ⟨7, 161390617380431822689444998887630345626001421494233632338659827039825565389174031404153820968391750484847384094536962320,
    16912656, 590295810513324474368, .between 1 3, [
      .earlier 2 16 106181136 false, .part 11 5 12306, .part 8 7 12306, .part 11 5 12306,
      .part 11 5 12306, .part 11 5 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 11 5 12306, .part 11 5 12306,
      .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 8 7 12306,
      .part 8 7 12306, .part 8 7 12306]⟩]

/-- The windows up to chunk 2 of the certificate for weight 4. -/
def known4_2 : List (List State) := known4_1 ++ [lines4_2.map Line.state]

/-- Chunk 2 of the certificate for weight 4 passes the check. -/
theorem check4_2 : chunkOK 4 parts known4_1 [] lines4_2 = true := by
  decide +kernel

/-- Lines 57 to 71 of the certificate for weight 4. -/
def lines4_3 : List Line := [
  ⟨7, 41315998049390537434503489930739896771534101014523345403691108317314849695157756188772537542283774968531423139573495042320,
    16912656, 590295810547684212736, .between 2 3, [
      .part 8 8 12306, .part 8 7 4131, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131,
      .part 8 7 4131, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306,
      .part 10 4 12306, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131, .part 8 7 4131,
      .part 8 7 4131, .part 8 7 4131, .part 8 7 4131, .part 10 4 12306, .part 10 4 12306,
      .part 10 4 12306]⟩,
  ⟨7, 41315998049390537434503489930739896771534101014523345403691108317314849695157756188772537542283774968531423139573495042320,
    16912656, 590295810513324474368, .between 1 3, [
      .earlier 3 0 106181136 false, .part 11 5 12306, .part 8 7 12306, .part 11 5 12306,
      .part 11 5 12306, .part 11 5 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 11 5 12306, .part 11 5 12306,
      .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 8 7 12306,
      .part 8 7 12306, .part 8 7 12306]⟩,
  ⟨6, 34175792574734561318320347298712833833643272357706444675964588901645485877066463529224047131955472,
    1188112, 590295810513324474368, .between 3 5, [
      .earlier 2 14 5517840 false, .small 0 5, .small 0 5, .earlier 2 15 5517840 false,
      .earlier 2 17 106181136 false, .earlier 2 15 5456400 false, .earlier 3 1 106181136 false,
      .earlier 2 15 5456400 false, .earlier 3 1 106181136 false, .earlier 2 15 5517840 false,
      .earlier 2 17 106181136 false, .earlier 2 15 5517840 false, .earlier 2 17 106181136 false,
      .earlier 2 15 5456400 false, .earlier 3 1 106181136 false, .part 8 8 12306, .part 8 8 12306,
      .part 8 8 12306, .part 8 8 12306, .part 8 8 12306, .part 8 8 12306, .part 8 8 12306,
      .part 8 8 12306]⟩,
  ⟨6, 34175792574734561318320347298712833833643272357706444675964588901645485877066463529224047131955472,
    1188112, 154618822656, .between 2 5, [
      .earlier 3 2 5517840 false, .part 3 6 37, .part 2 2 20498, .part 3 6 37, .part 3 6 37,
      .part 3 6 37, .part 2 2 20498, .part 2 2 20498, .part 2 2 20498, .part 2 2 20498,
      .part 2 2 20498, .part 2 2 20498, .part 3 6 37, .part 3 6 37, .part 3 6 37, .part 3 6 37,
      .part 3 6 37, .part 3 6 37, .part 2 2 20498, .part 2 2 20498, .part 2 2 20498,
      .part 10 4 12306, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131]⟩,
  ⟨6, 34175792574734561318320347298712833833643272357706444675964588901645485877066463529224047131955472,
    1188112, 17179869184, .between 1 5, [
      .earlier 3 3 5517840 false, .part 5 11 20498, .part 5 0 81, .part 5 11 20498,
      .part 5 11 20498, .part 5 11 20498, .part 5 0 81, .part 5 0 81, .part 5 0 81, .part 5 0 81,
      .part 5 0 81, .part 5 0 81, .part 5 11 20498, .part 5 11 20498, .part 5 11 20498,
      .part 5 11 20498, .part 5 11 20498, .part 5 11 20498, .part 5 0 81, .part 5 0 81,
      .part 5 0 81, .part 8 7 12306, .part 8 7 12306, .part 11 5 12306, .part 11 5 12306]⟩,
  ⟨6, 34175792574734561318320347298712833833643272357706444675964588901645485877066463529224047131955472,
    1188112, 0, .between 1 2, [
      .earlier 3 4 5517840 false, .part 6 3 18, .small 0 1, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .part 8 7 4146, .part 8 7 4162, .small 0 1, .small 0 1,
      .part 8 7 4146, .part 8 7 4162, .small 0 1, .small 0 1, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18,
      .part 8 7 4146, .part 8 7 4162, .small 0 1, .small 0 1, .part 6 3 18, .part 6 3 18,
      .part 8 7 4146, .part 8 7 4146]⟩,
  ⟨5, 69904,
    139808, 0, .between 1 2, [
      .earlier 2 5 274960 false, .earlier 2 10 274960 false, .earlier 2 10 274720 false,
      .earlier 2 12 274960 false, .earlier 2 12 213520 false, .earlier 3 5 5517840 false,
      .earlier 2 12 271120 false, .earlier 2 12 205840 false, .earlier 3 5 5517600 false,
      .earlier 2 12 271120 false, .earlier 2 12 205840 false, .earlier 3 5 5517600 false,
      .earlier 2 12 274960 false, .earlier 2 12 213520 false, .earlier 3 5 5517840 false,
      .earlier 2 12 274960 false, .earlier 2 12 213520 false, .earlier 3 5 5517840 false,
      .earlier 2 12 271120 false, .earlier 2 12 205840 false, .earlier 3 5 5517600 false,
      .part 11 5 12306, .part 11 5 16402, .part 11 5 12306, .part 11 5 16402, .part 11 5 12321,
      .part 11 5 16417, .part 11 5 8241, .part 11 5 8257, .small 0 1, .part 11 5 12321,
      .part 11 5 16417, .part 11 5 8241, .part 11 5 8257, .small 0 1, .part 10 4 12321,
      .part 10 4 16417, .part 10 4 12321, .part 10 4 16417, .part 10 4 12306, .part 10 4 16402,
      .part 10 4 8211, .part 10 4 8212, .small 0 1, .part 10 4 12306, .part 10 4 16402,
      .part 10 4 8211, .part 10 4 8212, .small 0 1, .part 10 4 16433, .part 10 4 16433,
      .part 10 4 16417, .part 10 4 12321, .part 10 4 12321, .part 10 4 16417, .part 10 4 16417,
      .part 10 4 12321, .part 10 4 12321, .part 10 4 16417, .part 11 5 16403, .part 11 5 16403,
      .part 11 5 16402, .part 11 5 12306, .part 11 5 12306, .part 11 5 16402, .part 11 5 16402,
      .part 11 5 12306, .part 11 5 12306, .part 11 5 16402, .part 10 4 16402, .part 10 4 12306,
      .part 10 4 12306, .part 10 4 16402, .part 11 5 16417, .part 11 5 12321, .part 11 5 12321,
      .part 11 5 16417, .part 10 4 8211, .part 10 4 8211, .part 11 5 8241, .part 10 4 8212,
      .part 11 5 8241, .part 11 5 8257, .small 0 1, .part 10 4 16402, .part 10 4 12306,
      .part 10 4 12306, .part 10 4 16402, .part 11 5 16417, .part 11 5 12321, .part 11 5 12321,
      .part 11 5 16417, .part 10 4 8211, .part 10 4 8211, .part 11 5 8241, .part 10 4 8212,
      .part 11 5 8241, .part 11 5 8257, .small 0 1, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 12306, .part 11 5 12306, .part 10 4 12306, .part 11 5 12306, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 12306, .part 11 5 12306, .part 10 4 12306, .part 11 5 12306,
      .part 10 4 12321, .part 11 5 12321, .part 10 4 12321, .part 11 5 12321, .part 11 5 8241,
      .part 11 5 8241, .part 10 4 12321, .part 11 5 12321, .part 10 4 12321, .part 11 5 12321,
      .part 11 5 8241, .part 11 5 8241]⟩,
  ⟨6, 115792089237316195423570985008687907853269984665640583382270697841979924943120,
    1188368, 590295810616403689472, .around 5, [
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .part 6 2 148739, .part 6 2 148739, .part 7 9 132149, .part 7 9 132149, .part 7 9 132149,
      .part 7 9 132149, .part 6 2 148739, .part 6 2 148739]⟩,
  ⟨6, 115792089237316195423570985008687907853269984665640583382270697841979924943120,
    1188368, 257698037760, .between 2 5, [
      .earlier 3 7 5517840 false, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .part 0 9 214274, .part 6 2 214274, .part 0 9 214274, .part 6 2 214274,
      .part 0 5 262949, .part 7 9 197669, .part 0 5 262949, .part 7 9 197669, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 11 5 13314,
      .part 0 5 262949, .part 7 9 197669, .part 8 8 4131, .part 9 2 266323, .part 0 9 214274,
      .part 6 2 214274, .part 8 8 4146, .part 11 5 13314, .part 0 5 262949, .part 7 9 197669,
      .part 8 8 4131, .part 9 2 266323, .part 0 9 214274, .part 6 2 214274]⟩,
  ⟨6, 115792089237316195423570985008687907853269984665640583382270697841979924943120,
    1188368, 120259084288, .between 1 5, [
      .earlier 3 8 5517840 false, .part 3 6 21, .small 0 1, .part 3 6 21, .small 0 1, .small 0 1,
      .part 3 6 21, .part 3 6 21, .small 0 1]⟩,
  ⟨6, 34175792574734561318436139387950150029066843342715132227005935709821156176529706384375306520629520,
    1188368, 590295810616403689472, .around 5, [
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .part 6 2 148739, .part 6 2 148739, .part 7 9 132149, .part 7 9 132149, .part 7 9 132149,
      .part 7 9 132149, .part 6 2 148739, .part 6 2 148739]⟩,
  ⟨6, 34175792574734561318436139387950150029066843342715132227005935709821156176529706384375306520629520,
    1188368, 257698037760, .between 2 5, [
      .earlier 3 10 5517840 false, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .part 0 9 214274, .part 6 2 214274, .part 0 9 214274, .part 6 2 214274,
      .part 0 5 262949, .part 7 9 197669, .part 0 5 262949, .part 7 9 197669, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 11 5 13314,
      .part 0 5 262949, .part 7 9 197669, .part 8 8 4131, .part 12 0 214273, .part 0 9 214274,
      .part 6 2 214274, .part 8 8 4146, .part 11 5 13314, .part 0 5 262949, .part 7 9 197669,
      .part 8 8 4131, .part 12 0 214273, .part 0 9 214274, .part 6 2 214274]⟩,
  ⟨6, 34175792574734561318436139387950150029066843342715132227005935709821156176529706384375306520629520,
    1188368, 120259084288, .between 1 5, [
      .earlier 3 11 5517840 false, .small 0 1, .part 5 0 81, .small 0 1, .part 5 0 81,
      .part 5 0 81, .small 0 1, .small 0 1, .part 5 0 81]⟩,
  ⟨8, 762145642166990290864648391612071384962047139809937804838706367394900740209297544754457420794081180689147028420573159074757742484312536650000,
    285286928, 3802951802898297493867831754752, .between 4 6, [
      .part 10 3 5391873, .part 6 4 213089, .part 6 2 214529, .part 6 4 213089, .part 6 4 213089,
      .part 6 2 214529, .part 6 2 214529, .part 6 2 214529, .part 6 2 214529, .part 6 4 213089,
      .part 6 4 213089, .part 6 4 213089, .part 6 4 213089, .part 6 2 214529, .part 6 2 214529]⟩,
  ⟨8, 762145642166990290864648391612071384962047139809937804838706367394900740209297544754457420794081180689147028420573159074757742484312536650000,
    285286928, 3802951801717705873150420451328, .between 2 6, [
      .earlier 3 13 1985229328 false, .part 0 6 270433, .part 0 9 148993, .part 0 6 270433,
      .part 0 6 270433, .part 0 9 148993, .part 0 9 148993, .part 0 9 148993, .part 0 9 148993,
      .part 0 6 270433, .part 0 6 270433, .part 0 6 270433, .part 0 6 270433, .part 0 9 148993,
      .part 0 9 148993]⟩]

/-- The windows up to chunk 3 of the certificate for weight 4. -/
def known4_3 : List (List State) := known4_2 ++ [lines4_3.map Line.state]

/-- Chunk 3 of the certificate for weight 4 passes the check. -/
theorem check4_3 : chunkOK 4 parts known4_2 [] lines4_3 = true := by
  decide +kernel

/-- Lines 72 to 94 of the certificate for weight 4. -/
def lines4_4 : List Line := [
  ⟨8, 762145642166990290864648391612071384962047139809937804838706367394900740209297544754457420794081180689147028420573159074757742484312536650000,
    285286928, 3802951801717705872875542544384, .between 1 6, [
      .earlier 3 14 1985229328 false, .small 0 1, .part 5 0 97, .part 6 4 213105, .small 0 1,
      .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 6 4 213105, .small 0 1,
      .part 6 4 213105, .small 0 1, .part 5 0 97, .part 5 0 97]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210552019845498636077424060437232783236667014990640373483704592,
    17965584, 3802951801717705872875542544384, .between 4 5, [
      .part 9 0 3293205, .part 7 9 197653, .small 0 5, .part 7 9 197653, .part 7 9 197653,
      .part 6 4 213089, .earlier 4 0 1985229328 false, .part 6 4 213089,
      .earlier 4 0 1985229328 false, .part 7 9 197653, .part 7 9 197653, .part 7 9 197653,
      .part 7 9 197653, .part 6 4 213089, .earlier 4 0 1985229328 false]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210552019845498636077424060437232783236667014990640373483704592,
    17965584, 1267650601261247069882136133632, .between 3 5, [
      .earlier 4 1 106181136 false, .part 0 5 262933, .part 0 6 266323, .part 0 5 262933,
      .part 0 5 262933, .part 0 6 266323, .part 0 6 266323, .part 0 6 266323, .part 0 6 266323,
      .part 0 5 262933, .part 0 5 262933, .part 0 5 262933, .part 0 5 262933, .part 0 6 266323,
      .part 0 6 266323]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210552019845498636077424060437232783236667014990640373483704592,
    17965584, 1267650600670951259523430481920, .between 2 5, [
      .earlier 4 2 106181136 false, .part 0 5 262677, .part 0 6 266322, .part 0 5 262677,
      .part 0 5 262677, .part 0 6 266322, .part 0 6 266322, .part 0 6 266322, .part 0 6 266322,
      .part 0 5 262677, .part 0 5 262677, .part 0 5 262677, .part 0 5 262677, .part 0 6 266322,
      .part 0 6 266322]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210552019845498636077424060437232783236667014990640373483704592,
    17965584, 1267650600670951259385991528448, .between 1 5, [
      .earlier 4 3 106181136 false, .part 3 6 21, .small 0 1, .part 3 6 21, .part 3 6 21,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .part 3 6 21, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .small 0 1, .small 0 1]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409621928159175800146616166356076570409482350981399035339320856848,
    17895952, 3802951801717705872875542544384, .between 4 5, [
      .part 8 12 2310165, .part 7 9 132117, .part 11 10 136020, .part 7 9 132117, .part 7 9 132117,
      .part 11 10 136020, .part 11 10 136020, .part 11 10 136020, .part 11 10 136020,
      .part 7 9 132117, .part 7 9 132117, .part 7 9 132117, .part 7 9 132117, .part 11 10 136020,
      .part 11 10 136020]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409621928159175800146616166356076570409482350981399035339320856848,
    17895952, 1267650601261247069882136133632, .between 3 5, [
      .earlier 4 5 106181136 false, .part 8 10 131861, .part 9 8 135251, .part 8 10 131861,
      .part 8 10 131861, .part 9 8 135251, .part 9 8 135251, .part 9 8 135251, .part 9 8 135251,
      .part 8 10 131861, .part 8 10 131861, .part 8 10 131861, .part 8 10 131861, .part 9 8 135251,
      .part 9 8 135251]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409621928159175800146616166356076570409482350981399035339320856848,
    17895952, 1267650600670951259523430481920, .between 2 5, [
      .earlier 4 6 106181136 false, .part 0 5 262677, .part 0 6 266322, .part 0 5 262677,
      .part 0 5 262677, .part 0 6 266322, .part 0 6 266322, .part 0 6 266322, .part 0 6 266322,
      .part 0 5 262677, .part 0 5 262677, .part 0 5 262677, .part 0 5 262677, .part 0 6 266322,
      .part 0 6 266322]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409621928159175800146616166356076570409482350981399035339320856848,
    17895952, 1267650600670951259385991528448, .between 1 5, [
      .earlier 4 7 106181136 false, .part 3 6 21, .small 0 1, .part 3 6 21, .part 3 6 21,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .part 3 6 21, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .small 0 1, .small 0 1]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409621928159175800146616166356076570409482350981399035339320856848,
    17895952, 442721857889288323072, .between 3 4, [
      .earlier 4 8 106181136 false, .small 0 3, .small 0 3, .part 7 9 132117, .part 6 4 147553,
      .small 1 3, .part 8 10 131861, .part 6 2 148993, .small 0 3, .part 8 10 131861,
      .part 6 2 148993, .small 0 3, .part 7 9 132117, .part 6 4 147553, .small 1 3,
      .part 7 9 132117, .part 6 4 147553, .small 1 3, .part 8 10 131861, .part 6 2 148993,
      .small 0 3]⟩,
  ⟨7, 630432099142347503312339486469666740432165113041181545665498774441084306644417917627696533542285279087052552488882448,
    17895952, 442721857889288323072, .between 3 4, [
      .part 5 12 9219, .small 0 3, .part 10 5 67, .part 6 4 147539, .part 6 4 147555, .small 0 3,
      .part 10 5 67, .part 10 5 67, .part 10 5 67, .part 10 5 67, .part 10 5 67, .part 10 5 67,
      .part 6 4 147539, .part 6 4 147555, .small 0 3, .part 6 4 147539, .part 6 4 147555,
      .small 0 3, .part 10 5 67, .part 10 5 67, .part 10 5 67]⟩,
  ⟨8, 2977131414714805823690660749208408920215827352861724472735644012171088793233490331279556850148701155727192198937747171619625326893462458640,
    286331408, 3802951801717705872875542544384, .between 4 5, [
      .part 8 12 2310165, .part 7 9 132117, .part 11 10 136020, .part 7 9 132117, .part 7 9 132117,
      .part 7 9 132117, .part 11 10 136020, .part 11 10 136020, .part 11 10 136020,
      .part 11 10 136020, .part 11 10 136020, .part 11 10 136020, .part 7 9 132117,
      .part 7 9 132117, .part 7 9 132117, .part 7 9 132117, .part 7 9 132117, .part 7 9 132117,
      .part 11 10 136020, .part 11 10 136020, .part 11 10 136020]⟩,
  ⟨8, 2977131414714805823690660749208408920215827352861724472735644012171088793233490331279556850148701155727192198937747171619625326893462458640,
    286331408, 1267650601261247069882136133632, .between 3 5, [
      .earlier 4 11 1985229328 false, .part 8 10 131861, .part 9 8 135251, .part 8 10 131861,
      .part 8 10 131861, .part 8 10 131861, .part 9 8 135251, .part 9 8 135251, .part 9 8 135251,
      .part 9 8 135251, .part 9 8 135251, .part 9 8 135251, .part 8 10 131861, .part 8 10 131861,
      .part 8 10 131861, .part 8 10 131861, .part 8 10 131861, .part 8 10 131861, .part 9 8 135251,
      .part 9 8 135251, .part 9 8 135251]⟩,
  ⟨8, 2977131414714805823690660749208408920215827352861724472735644012171088793233490331279556850148701155727192198937747171619625326893462458640,
    286331408, 1267650600670951259523430481920, .between 2 5, [
      .earlier 4 12 1985229328 false, .part 0 5 262677, .part 0 6 266322, .part 0 5 262677,
      .part 0 5 262677, .part 0 5 262677, .part 0 6 266322, .part 0 6 266322, .part 0 6 266322,
      .part 0 6 266322, .part 0 6 266322, .part 0 6 266322, .part 0 5 262677, .part 0 5 262677,
      .part 0 5 262677, .part 0 5 262677, .part 0 5 262677, .part 0 5 262677, .part 0 6 266322,
      .part 0 6 266322, .part 0 6 266322]⟩,
  ⟨8, 2977131414714805823690660749208408920215827352861724472735644012171088793233490331279556850148701155727192198937747171619625326893462458640,
    286331408, 1267650600670951259385991528448, .between 1 5, [
      .earlier 4 13 1985229328 false, .part 3 6 21, .small 0 1, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .small 0 1, .part 9 2 266355, .small 0 1, .small 0 1, .part 9 2 266355,
      .small 0 1, .part 3 6 21, .part 3 6 21, .part 3 6 21, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .small 0 1, .part 9 2 266355, .small 0 1]⟩,
  ⟨9, 54918381281044877722832337807365951561846143150354852195371535026346070437240128838938208073907786294058097743247237559667524881025702899246122960721595601168,
    4581229072, 442721858026727276544, .between 2 5, [
      .part 8 13 136500, .part 0 5 262677, .part 0 6 266322, .part 0 5 262677, .part 0 5 262677,
      .part 0 5 262677, .part 0 5 262677, .part 0 6 266322, .part 0 6 266322, .part 0 6 266322,
      .part 0 6 266322, .part 0 6 266322, .part 0 6 266322, .part 0 6 266322, .part 0 6 266322,
      .part 0 5 262677, .part 0 5 262677, .part 0 5 262677, .part 0 5 262677, .part 0 5 262677,
      .part 0 5 262677, .part 0 5 262677, .part 0 5 262677, .part 0 6 266322, .part 0 6 266322,
      .part 0 6 266322, .part 0 6 266322]⟩,
  ⟨9, 54918381281044877722832337807365951561846143150354852195371535026346070437240128838938208073907786294058097743247237559667524881025702899246122960721595601168,
    4581229072, 442721857889288323072, .between 1 5, [
      .earlier 4 15 36344967696 false, .part 3 6 21, .small 0 1, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .part 3 6 21, .small 0 1, .part 7 9 132119, .part 7 9 132120, .small 0 1,
      .small 0 1, .part 7 9 132119, .part 7 9 132120, .small 0 1, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .part 3 6 21, .part 3 6 21, .part 3 6 21, .part 3 6 21, .part 3 6 21,
      .small 0 1, .part 7 9 132119, .part 7 9 132120, .small 0 1]⟩,
  ⟨8, 2977131414714805823690660749208408920215827352861724472735644012171088793233490331279556850148701155727192198937747171619625326893462458640,
    286331408, 442721857889288323072, .between 3 4, [
      .earlier 4 14 1985229328 false, .small 1 3, .small 0 3, .part 7 9 132117, .part 6 4 147553,
      .part 9 1 71, .earlier 4 16 36344967696 false, .part 8 10 131861, .part 6 2 148993,
      .small 0 3, .small 0 3, .part 8 10 131861, .part 6 2 148993, .small 0 3, .small 0 3,
      .part 7 9 132117, .part 6 4 147553, .part 9 1 71, .earlier 4 16 36344967696 false,
      .part 7 9 132117, .part 6 4 147553, .part 9 1 71, .earlier 4 16 36344967696 false,
      .part 8 10 131861, .part 6 2 148993, .small 0 3, .small 0 3]⟩,
  ⟨8, 47634102635436893179041115505847407510903552553490546065348173858615417569030308468576612771050541893446487229624124048739996484954354618640,
    286331408, 442721857889288323072, .between 3 4, [
      .part 5 12 9219, .small 0 3, .part 10 5 67, .part 6 4 147539, .part 6 4 147555, .small 0 3,
      .small 0 3, .part 10 5 67, .part 10 5 67, .part 10 5 67, .part 10 5 67, .part 10 5 67,
      .part 10 5 67, .part 10 5 67, .part 10 5 67, .part 6 4 147539, .part 6 4 147555, .small 0 3,
      .small 0 3, .part 6 4 147539, .part 6 4 147555, .small 0 3, .small 0 3, .part 10 5 67,
      .part 10 5 67, .part 10 5 67, .part 10 5 67]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210552019845498636077424060437232783236667014990640373483704592,
    17965584, 442721857889288323072, .between 3 4, [
      .earlier 4 4 106181136 false, .earlier 4 9 106181136 false, .earlier 4 10 106181136 false,
      .part 9 8 135251, .part 8 6 204897, .earlier 4 17 1985229328 false, .part 8 10 131861,
      .part 9 8 143457, .earlier 4 18 1985229328 false, .part 8 10 131861, .part 9 8 143457,
      .earlier 4 18 1985229328 false, .part 9 8 135251, .part 8 6 204897,
      .earlier 4 17 1985229328 false, .part 9 8 135251, .part 8 6 204897,
      .earlier 4 17 1985229328 false, .part 8 10 131861, .part 9 8 143457,
      .earlier 4 18 1985229328 false, .part 6 2 148739, .part 6 2 148995, .small 0 3,
      .part 6 2 148739, .part 6 2 148995, .small 0 3, .part 7 9 132149, .part 7 9 132150,
      .small 0 3, .part 7 9 132149, .part 7 9 132150, .small 0 3, .part 7 9 132149,
      .part 7 9 132149, .part 6 2 148739, .part 7 9 132150, .part 6 2 148739, .part 6 2 148995,
      .small 0 3, .part 7 9 132149, .part 7 9 132149, .part 6 2 148739, .part 7 9 132150,
      .part 6 2 148739, .part 6 2 148995, .small 0 3]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210552019845498636099724805635763406378202733263288734989685008,
    17899792, 442721857889288323072, .between 3 4, [
      .earlier 4 8 106177296 false, .small 0 4, .part 5 12 5123, .part 9 2 266323,
      .part 12 0 214529, .small 1 4, .part 5 12 5123, .part 5 12 5123, .part 5 12 5123,
      .part 5 12 5123, .part 5 12 5123, .part 5 12 5123, .part 9 2 266323, .part 12 0 214529,
      .small 1 4, .part 9 2 266323, .part 12 0 214529, .small 1 4, .part 5 12 5123,
      .part 5 12 5123, .part 5 12 5123]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210552019845498636099724805635763406378202733263288734989685008,
    17899792, 147573952709935497216, .between 2 4, [
      .earlier 4 20 106181136 false, .small 0 2, .small 0 2, .part 7 9 197653, .part 6 4 213089,
      .small 1 2, .part 8 10 197141, .part 6 2 214529, .small 0 2, .part 8 10 197141,
      .part 6 2 214529, .small 0 2, .part 7 9 197653, .part 6 4 213089, .small 1 2,
      .part 7 9 197653, .part 6 4 213089, .small 1 2, .part 8 10 197141, .part 6 2 214529,
      .small 0 2]⟩,
  ⟨7, 630432099142347503312339486469666739987523490369887355238986192007722740487861176511636767630768156496666134671528208,
    17899792, 147573952709935497216, .between 2 4, [
      .part 5 12 5122, .small 0 2, .part 10 5 66, .part 6 4 213074, .part 6 4 213090, .small 0 2,
      .part 10 5 66, .part 10 5 66, .part 10 5 66, .part 10 5 66, .part 10 5 66, .part 10 5 66,
      .part 6 4 213074, .part 6 4 213090, .small 0 2, .part 6 4 213074, .part 6 4 213090,
      .small 0 2, .part 10 5 66, .part 10 5 66, .part 10 5 66]⟩]

/-- The windows up to chunk 4 of the certificate for weight 4. -/
def known4_4 : List (List State) := known4_3 ++ [lines4_4.map Line.state]

/-- Chunk 4 of the certificate for weight 4 passes the check. -/
theorem check4_4 : chunkOK 4 parts known4_3 [] lines4_4 = true := by
  decide +kernel

/-- Lines 95 to 112 of the certificate for weight 4. -/
def lines4_5 : List Line := [
  ⟨8, 186070713419675363981257326918471508297844527822423121254721647317433926877630929567652913897332622423423308966580900106716710035251007760,
    286335248, 442721857889288323072, .between 3 4, [
      .earlier 4 14 1985225488 false, .small 1 4, .part 5 12 5123, .part 9 2 266323,
      .part 12 0 214529, .part 9 1 71, .small 5 0, .part 5 12 5123, .part 5 12 5123,
      .part 5 12 5123, .part 5 12 5123, .part 5 12 5123, .part 5 12 5123, .part 5 12 5123,
      .part 5 12 5123, .part 9 2 266323, .part 12 0 214529, .part 9 1 71, .small 5 0,
      .part 9 2 266323, .part 12 0 214529, .part 9 1 71, .small 5 0, .part 5 12 5123,
      .part 5 12 5123, .part 5 12 5123, .part 5 12 5123]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423121254721647317433926877630929567652913897332622423423308966580900106716710035251007760,
    286335248, 147573952709935497216, .between 2 4, [
      .earlier 5 0 1985229328 false, .small 1 2, .small 0 2, .part 7 9 197653, .part 6 4 213089,
      .part 9 1 71, .earlier 4 16 36344963856 false, .part 8 10 197141, .part 6 2 214529,
      .small 0 2, .small 0 2, .part 8 10 197141, .part 6 2 214529, .small 0 2, .small 0 2,
      .part 7 9 197653, .part 6 4 213089, .part 9 1 71, .earlier 4 16 36344963856 false,
      .part 7 9 197653, .part 6 4 213089, .part 9 1 71, .earlier 4 16 36344963856 false,
      .part 8 10 197141, .part 6 2 214529, .small 0 2, .small 0 2]⟩,
  ⟨8, 47634102635436893179041115505847407510903552553490546065347729216992746273154885289297264422409040746099825685143621307253388007196057407760,
    286335248, 147573952709935497216, .between 2 4, [
      .part 5 12 5122, .small 0 2, .part 10 5 66, .part 6 4 213074, .part 6 4 213090, .small 0 2,
      .small 0 2, .part 10 5 66, .part 10 5 66, .part 10 5 66, .part 10 5 66, .part 10 5 66,
      .part 10 5 66, .part 10 5 66, .part 10 5 66, .part 6 4 213074, .part 6 4 213090, .small 0 2,
      .small 0 2, .part 6 4 213074, .part 6 4 213090, .small 0 2, .small 0 2, .part 10 5 66,
      .part 10 5 66, .part 10 5 66, .part 10 5 66]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210552019845498636077424060437232783236667014990640373483704592,
    17965584, 147573952709935497216, .between 2 4, [
      .earlier 4 19 106181136 false, .earlier 4 21 106181136 false, .earlier 4 22 106181136 false,
      .part 9 8 200786, .part 8 6 143457, .earlier 5 1 1985229328 false, .part 8 10 197141,
      .part 9 8 204897, .earlier 5 2 1985229328 false, .part 8 10 197141, .part 9 8 204897,
      .earlier 5 2 1985229328 false, .part 9 8 200786, .part 8 6 143457,
      .earlier 5 1 1985229328 false, .part 9 8 200786, .part 8 6 143457,
      .earlier 5 1 1985229328 false, .part 8 10 197141, .part 9 8 204897,
      .earlier 5 2 1985229328 false, .part 6 2 214274, .part 6 2 214530, .small 0 2,
      .part 6 2 214274, .part 6 2 214530, .small 0 2, .part 7 9 197669, .part 7 9 197670,
      .small 0 2, .part 7 9 197669, .part 7 9 197670, .small 0 2, .part 7 9 197669,
      .part 7 9 197669, .part 6 2 214274, .part 7 9 197670, .part 6 2 214274, .part 6 2 214530,
      .small 0 2, .part 7 9 197669, .part 7 9 197669, .part 6 2 214274, .part 7 9 197670,
      .part 6 2 214274, .part 6 2 214530, .small 0 2]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210552019845498636078817857012140947183012997382680896077828368,
    17961232, 120259084288, .between 2 3, [
      .part 8 8 4131, .part 6 3 35, .small 0 2, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 5 12 5123, .part 0 6 270419, .part 0 6 270435, .small 0 2,
      .part 5 12 5123, .part 0 6 270419, .part 0 6 270435, .small 0 2, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 5 12 5123, .part 0 6 270419, .part 0 6 270435, .small 0 2]⟩,
  ⟨7, 630432099142347503312339486469666739987523490369887355650362331338024251027997268725882557822798105297101623102804240,
    17895696, 120259084288, .between 2 3, [
      .part 8 8 4131, .part 6 3 35, .part 5 12 5122, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .small 0 2, .part 5 12 5122, .part 5 12 5122, .part 5 12 5122, .small 0 2,
      .part 5 12 5122, .part 5 12 5122, .part 5 12 5122, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .small 0 2,
      .part 5 12 5122, .part 5 12 5122, .part 5 12 5122]⟩,
  ⟨7, 630432099142347503859152167665419721051006272304539757130862606853625913805137238844031216913800440722878643728027920,
    16912656, 120259084288, .between 2 3, [
      .part 8 8 4131, .part 6 3 35, .part 0 6 274514, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 5 12 5123, .part 0 6 274514, .part 0 6 274514, .part 5 12 5123, .part 0 6 274514,
      .part 0 6 274514, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 5 12 5123, .part 0 6 274514, .part 0 6 274514]⟩,
  ⟨7, 10717345685419334181655773752106431874058293968764288861517606799889590107500131457204625427328646801978288915907350800,
    1184016, 120259084288, .between 2 3, [
      .part 8 8 4131, .part 6 3 35, .part 0 6 274530, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 5 12 5123, .part 0 6 270419, .part 0 6 274530, .part 5 12 5123, .part 0 6 270419,
      .part 0 6 274530, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 5 12 5123, .part 0 6 270419, .part 0 6 274530]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423090172019371705768793851237087088265394785490733579294263580708680957153318981978820880,
    286396688, 120259084288, .between 2 3, [
      .part 8 8 4131, .part 6 3 35, .small 0 2, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 6 3 35, .part 5 12 5123, .part 0 6 270419, .part 0 6 270435, .small 0 2,
      .small 0 2, .part 5 12 5123, .part 0 6 270419, .part 0 6 270435, .small 0 2, .small 0 2,
      .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 5 12 5123, .part 0 6 270419,
      .part 0 6 270435, .small 0 2, .small 0 2]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210552019845498636077424060437232783236667014990640373483704592,
    17965584, 120259084288, .between 2 3, [
      .earlier 5 3 106181136 false, .earlier 5 4 106181136 false, .earlier 5 4 106177296 false,
      .earlier 5 5 106181136 false, .earlier 5 6 106181136 false, .earlier 5 7 106181136 false,
      .earlier 5 8 1985229328 false, .earlier 5 5 106177296 false, .earlier 5 6 106177296 false,
      .earlier 5 7 106177296 false, .earlier 5 8 1985225488 false, .earlier 5 5 106177296 false,
      .earlier 5 6 106177296 false, .earlier 5 7 106177296 false, .earlier 5 8 1985225488 false,
      .earlier 5 5 106181136 false, .earlier 5 6 106181136 false, .earlier 5 7 106181136 false,
      .earlier 5 8 1985229328 false, .earlier 5 5 106181136 false, .earlier 5 6 106181136 false,
      .earlier 5 7 106181136 false, .earlier 5 8 1985229328 false, .earlier 5 5 106177296 false,
      .earlier 5 6 106177296 false, .earlier 5 7 106177296 false, .earlier 5 8 1985225488 false,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 11 5 13314, .part 0 9 214274,
      .part 0 9 214530, .small 0 2, .part 8 8 4146, .part 11 5 13314, .part 0 9 214274,
      .part 0 9 214530, .small 0 2, .part 8 8 4146, .part 8 8 4146, .part 8 8 4131, .small 0 2,
      .part 0 5 262949, .part 0 5 262950, .small 0 2, .part 8 8 4131, .small 0 2, .part 0 5 262949,
      .part 0 5 262950, .small 0 2, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 9 2 266323,
      .part 12 0 214529, .small 0 2, .part 11 5 13314, .part 0 5 262949, .part 0 5 262949,
      .part 11 5 13314, .part 0 9 214274, .part 0 5 262950, .part 11 5 13314, .part 0 9 214274,
      .part 0 9 214530, .small 0 2, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 9 2 266323, .part 12 0 214529, .small 0 2,
      .part 11 5 13314, .part 0 5 262949, .part 0 5 262949, .part 11 5 13314, .part 0 9 214274,
      .part 0 5 262950, .part 11 5 13314, .part 0 9 214274, .part 0 9 214530, .small 0 2]⟩,
  ⟨5, 115792089237316195423570985008687907853269984665640564039457584007913129644304,
    139808, 120259084288, .around 1, [
      .small 0 1, .earlier 3 9 5517840 false, .earlier 3 12 5517840 false,
      .earlier 5 9 106181136 false, .earlier 5 9 90452496 false, .earlier 5 9 106181136 false]⟩,
  ⟨5, 115792089237316195423570985008687907853269984665640565248383403622542304350480,
    74256, 51539607552, .around 1, [
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 1 1, .small 0 1,
      .small 1 1, .small 0 1, .small 1 1, .small 1 1, .small 1 1, .small 0 1, .small 1 1]⟩,
  ⟨5, 1968465517034375322200706745147694433505589739315889588670778928134523203883280,
    74256, 120259084288, .between 2 4, [
      .part 5 12 9217, .part 5 12 13313, .part 11 5 9217, .part 11 5 13313, .part 5 12 13313,
      .part 11 5 9217, .part 11 5 9217, .part 11 5 9217, .part 11 5 9217, .part 11 5 13313,
      .part 5 12 13313, .part 11 5 13313, .part 5 12 13313, .part 11 5 9217, .part 11 5 9217,
      .part 11 5 13314, .part 11 5 13314, .small 0 2, .small 0 2, .small 0 2, .part 11 5 13314,
      .small 0 2, .part 11 5 13314]⟩,
  ⟨5, 1968465517034375322200706745147694433505589739315889588670778928134523203883280,
    74256, 51539607552, .between 1 4, [
      .earlier 5 12 274960 false, .small 0 1, .part 10 5 65, .small 0 1, .part 10 5 65,
      .part 10 5 65, .small 0 1, .small 0 1, .part 10 5 65]⟩,
  ⟨8, 11629419588740287144289824903791303194620961900209078122166513589894800073034193285691484590330853452807777024983319557035806829536350480,
    286335488, 32667107224410092494549997649962916118528, .between 5 6, [
      .part 9 5 6561873, .part 2 2 1302, .small 0 5, .part 2 2 1302, .part 2 2 1302,
      .part 2 2 1302, .part 8 1 328470, .part 4 3 1393, .small 2 5, .part 8 1 328470,
      .part 4 3 1393, .small 2 5, .part 2 2 1302, .part 2 2 1302, .part 2 2 1302, .part 2 2 1302,
      .part 2 2 1302, .part 2 2 1302, .part 8 1 328470, .part 4 3 1393, .small 2 5]⟩,
  ⟨8, 11629419588740289726539702990699892850540133903220952452346590816634360145460788249491878975657069623314026374321864657584502235599999248,
    269488640, 10889035741470030832894022774329750585344, .between 2 3, [
      .part 5 12 9219, .part 8 8 4131, .part 8 8 4146, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 8 8 4146]⟩,
  ⟨9, 224945689727159819140526937013718681683774582454798822354930629170725782255024168624668240065662828799192692710883108079005843473345484082494578195034593852133648,
    4564460032, 10889035741470030835255206015764573192192, .between 5 7, [
      .part 4 7 4327249, .part 4 3 1393, .part 4 3 1873, .part 4 3 1393, .part 4 3 1393,
      .part 4 3 1393, .part 4 3 1873, .part 4 3 1873, .part 4 3 1873, .part 4 3 1873,
      .part 4 3 1873, .part 4 3 1873, .part 4 3 1393, .part 4 3 1393, .part 4 3 1393,
      .part 4 3 1393, .part 4 3 1393, .part 4 3 1393, .part 4 3 1873, .part 4 3 1873,
      .part 4 3 1873]⟩,
  ⟨9, 224945689727159819140526937013718681683774582454798822354930629170725782255024168624668240065662828799192692710883108079005843473345484082494578195034593852133648,
    4564460032, 10889035741470030832894022774329750585344, .between 2 7, [
      .earlier 5 16 36344967696 false, .part 3 13 132465, .part 3 12 159825, .part 3 13 132465,
      .part 3 13 132465, .part 3 13 132465, .part 3 12 159825, .part 3 12 159825,
      .part 3 12 159825, .part 3 12 159825, .part 3 12 159825, .part 3 12 159825,
      .part 3 13 132465, .part 3 13 132465, .part 3 13 132465, .part 3 13 132465,
      .part 3 13 132465, .part 3 13 132465, .part 3 12 159825, .part 3 12 159825,
      .part 3 12 159825, .part 0 9 214786, .part 0 9 214786, .part 0 5 262951, .part 0 5 262951,
      .part 0 5 262951, .part 0 5 262951, .part 0 9 214786, .part 0 9 214786, .part 0 5 262951,
      .part 0 5 262951, .part 0 9 214786, .part 0 9 214786]⟩]

/-- The windows up to chunk 5 of the certificate for weight 4. -/
def known4_5 : List (List State) := known4_4 ++ [lines4_5.map Line.state]

/-- Chunk 5 of the certificate for weight 4 passes the check. -/
theorem check4_5 : chunkOK 4 parts known4_4 [] lines4_5 = true := by
  decide +kernel

/-- Lines 113 to 132 of the certificate for weight 4. -/
def lines4_6 : List Line := [
  ⟨8, 11629419588740287144289824903791303194620961900209078122166513589894800073034193285691484590330853452807777024983319557035806829536350480,
    286335488, 10889035741470030832894022774329750585344, .between 4 6, [
      .earlier 5 14 1985229328 false, .part 9 9 5251398, .small 0 6, .part 9 9 5251398,
      .part 9 9 5251398, .part 9 9 5251398, .earlier 5 15 1985229328 false, .part 10 11 4327249,
      .earlier 5 17 36344967696 false, .earlier 5 15 1985229328 false, .part 10 11 4327249,
      .earlier 5 17 36344967696 false, .part 9 9 5251398, .part 9 9 5251398, .part 9 9 5251398,
      .part 9 9 5251398, .part 9 9 5251398, .part 9 9 5251398, .earlier 5 15 1985229328 false,
      .part 10 11 4327249, .earlier 5 17 36344967696 false]⟩,
  ⟨8, 11629419588740287144289824903791303194620961900209078122166513589894800073034193285691484590330853452807777024983319557035806829536350480,
    286335488, 10889035741470030831713431153612339281920, .between 2 6, [
      .earlier 6 0 1985229328 false, .part 1 4 328214, .part 1 3 331874, .part 1 4 328214,
      .part 1 4 328214, .part 1 4 328214, .part 1 3 331874, .part 1 3 331874, .part 1 3 331874,
      .part 1 3 331874, .part 1 3 331874, .part 1 3 331874, .part 1 4 328214, .part 1 4 328214,
      .part 1 4 328214, .part 1 4 328214, .part 1 4 328214, .part 1 4 328214, .part 1 3 331874,
      .part 1 3 331874, .part 1 3 331874, .part 0 9 214530, .part 0 9 214530, .part 0 5 262950,
      .part 0 5 262950, .part 0 5 262950, .part 0 5 262950, .part 0 9 214530, .part 0 9 214530,
      .part 0 5 262950, .part 0 5 262950, .part 0 9 214530, .part 0 9 214530]⟩,
  ⟨8, 11629419588740287144289824903791303194620961900209078122166513589894800073034193285691484590330853452807777024983319557035806829536350480,
    286335488, 10889035741470030831123135343253633630208, .between 2 5, [
      .earlier 6 1 1985229328 false, .part 9 2 270417, .part 12 0 83202, .part 9 2 270417,
      .part 9 2 270417, .part 9 2 270417, .part 9 2 270417, .part 12 0 83202, .part 12 0 83202,
      .part 12 0 83202, .part 12 0 83202, .part 12 0 83202, .part 12 0 83202, .part 12 0 83202,
      .part 12 0 83202, .part 9 2 270417, .part 9 2 270417, .part 9 2 270417, .part 9 2 270417,
      .part 9 2 270417, .part 9 2 270417, .part 9 2 270417, .part 9 2 270417, .part 12 0 83202,
      .part 12 0 83202, .part 12 0 83202, .part 12 0 83202, .part 7 5 214274, .part 7 5 214274,
      .part 7 10 17189, .part 7 10 17189, .part 7 10 17189, .part 7 10 17189, .part 7 10 17189,
      .part 7 5 214274, .part 7 5 214274, .part 7 5 214274, .part 7 10 17189, .part 7 10 17189,
      .part 7 10 17189, .part 7 5 214274, .part 7 5 214274, .part 7 5 214274]⟩,
  ⟨8, 11629419588740289726539702990699892850540133903220952451901949193963065849721983998501330717291475969351373813748396012242985109002653968,
    269492480, 10889035741470030830827987438074280804352, .between 2 3, [
      .part 5 12 13314, .part 8 8 4131, .part 8 8 4146, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146]⟩,
  ⟨8, 47645732055025633466184774898652056466594861175904285476729937849867115938818708930563110408363294175492196229385367959795433173652110053648,
    17834240, 10889035741470030830827987438074280804352, .between 2 3, [
      .part 5 12 13314, .part 8 8 4131, .part 8 8 4146, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146]⟩,
  ⟨9, 878694100496718043517694931702007072097632008243246883705685943737649736553022170828052373557685245664551781568265792756651399563176792661424300473509384032528,
    4581236992, 10889035741470030830827987438074280804352, .between 2 3, [
      .part 5 12 13314, .part 8 8 4131, .part 8 8 4146, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4146]⟩,
  ⟨8, 11629419588740287144289824903791303194620961900209078122166513589894800073034193285691484590330853452807777024983319557035806829536350480,
    286335488, 10889035741470030830827987438074280804352, .between 2 4, [
      .earlier 6 2 1985229328 false, .small 1 4, .small 2 4, .small 5 0, .small 5 0, .small 2 4,
      .small 5 0, .small 5 0, .earlier 6 3 1985229328 false, .earlier 6 4 1985229328 false,
      .earlier 6 5 36344967696 false, .small 5 0, .earlier 6 3 1985229328 false,
      .earlier 6 4 1985229328 false, .earlier 6 5 36344967696 false, .small 5 0, .small 5 0,
      .small 2 4, .small 5 0, .small 5 0, .small 5 0, .small 2 4, .small 5 0, .small 5 0,
      .earlier 6 3 1985229328 false, .earlier 6 4 1985229328 false, .earlier 6 5 36344967696 false,
      .part 11 5 13314, .part 11 5 13314, .part 10 11 398116, .part 10 11 398116,
      .part 10 2 200802, .part 10 11 398116, .part 10 11 398116, .part 11 5 13314,
      .part 11 5 13314, .part 11 5 13314, .part 10 2 200802, .part 10 11 398116,
      .part 10 11 398116, .part 11 5 13314, .part 11 5 13314, .part 11 5 13314]⟩,
  ⟨6, 34175792574734682735241903496017082495436019812646797377433376468541234416014240885507761020866832,
    1122832, 10889035741470030830827987438074280804352, .around 1, [
      .small 0 1, .small 1 1, .small 1 1, .earlier 6 6 1985229328 false,
      .earlier 6 6 1733571088 false, .earlier 6 6 1985229328 false]⟩,
  ⟨7, 630432099142311667430640434177034446285409957552535148644515537799484988129621594965598910254137538254354165843104016,
    17830144, 10889035741470030830827987438005561327616, .between 2 3, [
      .part 8 8 4131, .part 6 3 35, .small 0 2, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 7 6 147539, .part 7 6 147555, .part 0 6 270451, .part 7 6 147539, .part 7 6 147555,
      .part 0 6 270451, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 7 6 147539, .part 7 6 147555, .part 0 6 270451]⟩,
  ⟨8, 630432099142311667430640434177034446285409957552535148644515537799485079472080131572123134038093600630002371744764176,
    286269696, 10889035741470030833336744632030060347392, .between 3 7, [
      .part 8 13 206612, .part 0 5 262951, .part 0 6 270451, .part 6 4 147539, .part 6 4 147555,
      .part 0 5 262951, .part 7 9 132149, .part 7 9 132150, .part 0 6 270451, .part 7 9 132149,
      .part 7 9 132150, .part 0 6 270451, .part 6 4 147539, .part 6 4 147555, .part 0 5 262951,
      .part 6 4 147539, .part 6 4 147555, .part 0 5 262951, .part 7 9 132149, .part 7 9 132150,
      .part 0 6 270451]⟩,
  ⟨8, 630432099142311667430640434177034446285409957552535148644515537799485079472080131572123134038093600630002371744764176,
    286269696, 10889035741470030830975561390595237740544, .between 2 7, [
      .earlier 6 9 1985229328 false, .part 3 6 39, .small 0 2, .part 6 4 213074, .part 6 4 213090,
      .part 3 6 39, .part 7 9 197669, .part 7 9 197670, .small 0 2, .part 7 9 197669,
      .part 7 9 197670, .small 0 2, .part 6 4 213074, .part 6 4 213090, .part 3 6 39,
      .part 6 4 213074, .part 6 4 213090, .part 3 6 39, .part 7 9 197669, .part 7 9 197670,
      .small 0 2]⟩,
  ⟨8, 630432099142311667430640434177034446285409957552535148644515537799485079472080131572123134038093600630002371744764176,
    286269696, 10889035741470030830827987438005561327616, .between 2 3, [
      .earlier 6 10 1985229328 false, .part 8 8 4131, .part 8 8 4146, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4146]⟩,
  ⟨8, 186070713419675363981257326918471472461962828770130457878346900947796192905674383909304393970851700581945896277511933106847171660174332176,
    286269696, 10889035741470030833336744632030060347392, .between 3 7, [
      .part 12 9 225812, .part 0 6 274546, .part 0 9 214786, .part 6 4 147539, .part 6 4 147555,
      .part 0 6 274546, .part 7 9 132149, .part 7 9 132150, .part 0 9 214786, .part 7 9 132149,
      .part 7 9 132150, .part 0 9 214786, .part 6 4 147539, .part 6 4 147555, .part 0 6 274546,
      .part 6 4 147539, .part 6 4 147555, .part 0 6 274546, .part 7 9 132149, .part 7 9 132150,
      .part 0 9 214786]⟩,
  ⟨8, 186070713419675363981257326918471472461962828770130457878346900947796192905674383909304393970851700581945896277511933106847171660174332176,
    286269696, 10889035741470030830975561390595237740544, .between 2 7, [
      .earlier 6 12 1985229328 false, .small 0 2, .part 5 0 114, .part 6 4 213074,
      .part 6 4 213090, .small 0 2, .part 7 9 197669, .part 7 9 197670, .part 5 0 114,
      .part 7 9 197669, .part 7 9 197670, .part 5 0 114, .part 6 4 213074, .part 6 4 213090,
      .small 0 2, .part 6 4 213074, .part 6 4 213090, .small 0 2, .part 7 9 197669,
      .part 7 9 197670, .part 5 0 114]⟩,
  ⟨8, 186070713419675363981257326918471472461962828770130457878346900947796192905674383909304393970851700581945896277511933106847171660174332176,
    286269696, 10889035741470030830827987438005561327616, .between 2 3, [
      .earlier 6 13 1985229328 false, .part 8 8 4131, .part 8 8 4146, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4146]⟩,
  ⟨7, 630432099142311667977453115372787427378535514331940496564826124807612265855940976797489179984924981594551913493303568,
    16781568, 10889035741470030830827987438005561327616, .between 2 3, [
      .part 8 8 4131, .part 6 3 35, .part 7 6 213074, .part 6 3 35, .part 6 3 35, .part 7 6 213074,
      .part 7 6 213074, .part 7 6 213074, .part 7 6 213074, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 6 3 35, .part 7 6 213074, .part 7 6 213074]⟩,
  ⟨8, 186070713419675363981257326918471472461962828770130457878346900947796194590671050606219381137541537317247721543779805498024992251744096528,
    286265600, 10889035741470030830827987438005561327616, .between 2 3, [
      .part 8 8 4131, .part 6 3 35, .part 0 6 274546, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 7 6 147539, .part 7 6 147555, .small 0 2, .part 0 6 274546,
      .part 7 6 147539, .part 7 6 147555, .small 0 2, .part 0 6 274546, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 7 6 147539, .part 7 6 147555, .small 0 2, .part 0 6 274546]⟩,
  ⟨8, 186070713419675363981257326918472045836616826288008360583570726469531392046921675979585328368418359235841408368978522103847822975691657488,
    285221120, 10889035741470030830827987438005561327616, .between 2 3, [
      .part 7 9 197669, .part 8 8 4131, .part 8 8 4146, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146]⟩,
  ⟨8, 762145642166990290864648391612071384926071820877180595165151245631552354113284323657579629981423923044225296467196001730415414317992242057488,
    285221120, 10889035741470030830827987438005561327616, .between 2 3, [
      .part 6 4 213074, .part 8 8 4131, .part 8 8 4146, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146]⟩,
  ⟨9, 3432398830068426606041266391772078205865141248476543614507327341177807783104738807757652121099492099129511132746372336081254523756791863482596304802608582928,
    4581236992, 10889035741470030830827987438005561327616, .between 2 3, [
      .earlier 4 16 27253805856 false, .part 8 8 4131, .part 8 8 4146, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131,
      .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4131, .part 8 8 4146,
      .part 8 8 4146, .part 8 8 4146, .part 8 8 4146, .part 8 8 4146]⟩]

/-- The windows up to chunk 6 of the certificate for weight 4. -/
def known4_6 : List (List State) := known4_5 ++ [lines4_6.map Line.state]

/-- Chunk 6 of the certificate for weight 4 passes the check. -/
theorem check4_6 : chunkOK 4 parts known4_5 [] lines4_6 = true := by
  decide +kernel

/-- Lines 133 to 150 of the certificate for weight 4. -/
def lines4_7 : List Line := [
  ⟨7, 630432099142311667430640434177034446285409957552535148644515537799484988128227798390690746307791555862313643248980240,
    17834496, 10889035741470030830827987438005561327616, .around 2, [
      .small 0 2, .earlier 6 8 106181136 false, .small 0 5, .small 0 6,
      .earlier 6 11 1985229328 false, .earlier 6 8 106177296 false, .small 0 5, .small 0 6,
      .earlier 6 14 1985229328 false, .earlier 6 15 106181136 false, .earlier 6 15 90452496 false,
      .earlier 6 16 1985229328 false, .earlier 6 15 106177296 false, .part 8 8 1110,
      .earlier 6 17 1985229328 false, .earlier 6 15 90448656 false, .part 8 8 1125,
      .earlier 6 17 1969500688 false, .earlier 6 16 1985225488 false,
      .earlier 6 18 1985229328 false, .earlier 6 18 1969500688 false,
      .earlier 6 19 36344967696 false, .earlier 6 15 106177296 false, .earlier 6 15 90448656 false,
      .earlier 6 16 1985225488 false, .earlier 6 15 106181136 false, .part 8 8 1125,
      .earlier 6 18 1985229328 false, .earlier 6 15 90452496 false, .part 8 8 1110,
      .earlier 6 18 1969500688 false, .earlier 6 16 1985229328 false,
      .earlier 6 17 1985229328 false, .earlier 6 17 1969500688 false,
      .earlier 6 19 32318435856 false, .earlier 6 15 106181136 false, .earlier 6 15 90452496 false,
      .earlier 6 16 1985229328 false, .earlier 6 15 106177296 false, .part 8 8 1110,
      .earlier 6 17 1985229328 false, .earlier 6 15 90448656 false, .part 8 8 1125,
      .earlier 6 17 1969500688 false, .earlier 6 16 1985225488 false,
      .earlier 6 18 1985229328 false, .earlier 6 18 1969500688 false,
      .earlier 6 19 36344967696 false, .part 7 5 214274, .part 7 5 214530, .part 0 9 214786,
      .part 7 5 214274, .part 7 5 214530, .part 0 9 214786, .part 7 10 17189, .part 7 10 17190,
      .part 0 5 262951, .part 7 10 17189, .part 7 10 17190, .part 0 5 262951, .part 7 10 17189,
      .part 7 10 17189, .part 7 5 214274, .part 7 10 17190, .part 7 5 214274, .part 7 5 214530,
      .part 0 5 262951, .part 7 10 17189, .part 7 10 17189, .part 7 5 214274, .part 7 10 17190,
      .part 7 5 214274, .part 7 5 214530, .part 0 5 262951]⟩,
  ⟨6, 34175792574734682735241903496017082495436019812646797377433376468541234416014240885507761020866832,
    1122832, 10889035741470030830827987438005561327616, .between 1 4, [
      .earlier 6 7 5517840 false, .small 1 1, .small 0 1, .earlier 7 0 106181136 false, .small 0 1,
      .small 0 1, .earlier 7 0 106181136 false, .earlier 7 0 106181136 false, .small 0 1]⟩,
  ⟨6, 34175792574734682735241903496017082495436019812646797377433376468541234416014240885507761020866832,
    1122832, 188978561024, .between 4 5, [
      .earlier 7 1 5517840 false, .part 9 1 69, .small 0 4, .part 9 1 69, .part 9 1 69,
      .part 9 1 69, .part 5 11 21506, .part 5 11 21507, .small 0 4, .part 5 11 21506,
      .part 5 11 21507, .small 0 4, .part 9 1 69, .part 9 1 69, .part 9 1 69, .part 9 1 69,
      .part 9 1 69, .part 9 1 69, .part 5 11 21506, .part 5 11 21507, .small 0 4, .part 9 1 69,
      .part 9 1 69, .part 11 5 13314, .part 11 5 13314]⟩,
  ⟨6, 34175792574734682735241903496017082495436019812646797377433376468541234416014240885507761020866832,
    1122832, 51539607552, .between 1 5, [
      .earlier 7 2 5517840 false, .small 0 1, .part 5 0 81, .small 0 1, .small 0 1, .part 9 1 69,
      .part 5 0 81, .part 9 1 69, .part 5 0 81, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .part 9 1 69, .part 5 0 81]⟩,
  ⟨6, 139984046386112763159842111001044801757925044283910743625682824399976307838368072678346811919474626832,
    1122832, 120259084288, .between 2 4, [
      .part 5 12 9217, .part 5 12 13313, .part 11 5 9217, .part 11 5 13313, .part 5 11 21505,
      .part 5 12 13313, .part 11 5 9217, .part 11 5 9217, .part 11 5 9217, .part 11 5 9217,
      .part 11 5 9217, .part 11 5 9217, .part 11 5 13313, .part 5 11 21505, .part 5 12 13313,
      .part 11 5 13313, .part 5 11 21505, .part 5 12 13313, .part 11 5 9217, .part 11 5 9217,
      .part 11 5 9217, .part 11 5 13314, .part 11 5 13314, .small 0 2, .small 0 2, .part 8 1 21284,
      .small 0 2, .part 11 5 13314, .part 11 5 13314, .part 8 1 21284, .small 0 2,
      .part 11 5 13314, .part 11 5 13314]⟩,
  ⟨6, 139984046386112763159842111001044801757925044283910743625682824399976307838368072678346811919474626832,
    1122832, 51539607552, .between 1 4, [
      .earlier 7 4 5517840 false, .small 0 1, .part 10 5 65, .small 0 1, .small 0 1, .part 10 5 65,
      .part 10 5 65, .part 10 5 65, .part 10 5 65, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .part 10 5 65, .part 10 5 65]⟩,
  ⟨5, 115792089237316195423570985008687907853269984665640564039457584007913129644304,
    139808, 51539607552, .between 1 4, [
      .earlier 5 10 274960 false, .earlier 5 11 274960 false, .earlier 5 13 274960 false,
      .earlier 7 3 5517840 false, .earlier 7 5 5517840 false, .earlier 7 5 5517840 false,
      .earlier 7 3 5517840 false, .earlier 7 3 5517840 false, .earlier 7 5 5517840 false,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1]⟩,
  ⟨5, 115792089237316195423570985008687907853269984665640564115015447733827453063440,
    135696, 51539607552, .between 2 3, [
      .part 8 8 8211, .part 10 4 8211, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211,
      .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 8 7 4146, .part 8 7 4146,
      .part 8 7 4146, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211,
      .part 8 7 4146, .part 10 4 8211, .part 8 7 4146]⟩,
  ⟨5, 115792089237316195423570985008687907853269984665640564115015447733827453063440,
    135696, 17179869184, .between 1 3, [
      .earlier 7 7 274960 false, .part 6 3 19, .small 0 1, .part 6 3 19, .part 6 3 19, .small 0 1,
      .small 0 1, .small 0 1, .small 0 1, .part 6 3 19, .part 6 3 19, .part 6 3 19, .part 6 3 19,
      .small 0 1, .small 0 1]⟩,
  ⟨5, 115792089237316195524004612774874800074642615436963226697095271119337681850640,
    135696, 51539607552, .between 2 3, [
      .part 8 8 8241, .part 8 7 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241,
      .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 8 7 8241,
      .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241,
      .part 11 5 8241, .part 8 7 8241, .part 11 5 8241]⟩,
  ⟨5, 115792089237316195524004612774874800074642615436963226697095271119337681850640,
    135696, 17179869184, .between 1 3, [
      .earlier 7 9 274960 false, .small 0 1, .part 6 3 49, .small 0 1, .small 0 1, .part 6 3 49,
      .part 6 3 49, .part 6 3 49, .part 6 3 49, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .part 6 3 49, .part 6 3 49]⟩,
  ⟨5, 1968465517034375733576846075449204972247885378653515834430303200255403364454672,
    70160, 17179869184, .around 3, [
      .part 8 8 8211, .small 0 1, .part 8 7 4146, .part 8 8 8211, .part 8 8 8211, .part 6 3 19,
      .part 10 4 8211, .part 8 8 8211, .part 8 8 8211, .small 0 1, .small 0 1, .part 8 7 4146,
      .part 8 7 4146, .part 6 3 19, .part 10 4 8211, .part 8 8 8211, .part 6 3 19, .part 10 4 8211,
      .part 8 8 8211, .part 8 8 8211, .part 6 3 19, .part 6 3 19, .part 10 4 8211, .part 10 4 8211,
      .small 0 1, .part 8 7 4146, .part 8 8 8211, .small 0 1, .part 8 7 4146, .part 8 8 8211,
      .part 8 8 8211, .small 0 1, .small 0 1, .part 8 7 4146, .part 8 7 4146, .part 6 3 19,
      .part 10 4 8211, .part 8 8 8211, .part 6 3 19, .part 10 4 8211, .part 8 8 8211,
      .part 8 8 8211]⟩,
  ⟨6, 34175792574734561318436139387950156611085072627539300846882665939223176107548726782420674238484752,
    1184272, 51539607552, .between 2 3, [
      .part 8 8 8211, .part 10 4 8211, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146,
      .part 8 7 4146, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 8 7 4146, .part 8 7 4146,
      .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 8 7 4146, .part 8 7 4146, .part 10 4 8211,
      .part 10 4 8211, .part 8 7 4146, .part 8 7 4146]⟩,
  ⟨6, 34175792574734561318436139387950156611085072627539300846882665939223176107548726782420674238484752,
    1184272, 17179869184, .between 1 3, [
      .earlier 7 12 5517840 false, .part 6 3 19, .small 0 1, .part 6 3 19, .part 6 3 19,
      .part 6 3 19, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .part 6 3 19, .part 6 3 19, .part 6 3 19, .part 6 3 19, .part 6 3 19, .part 6 3 19,
      .small 0 1, .small 0 1, .small 0 1]⟩,
  ⟨5, 474400189605284452650470759208360545367068499805900713533524285187146145861734672,
    70160, 17179869184, .around 3, [
      .part 8 8 8241, .part 6 3 49, .part 11 5 8241, .part 8 8 8241, .part 8 8 8241, .small 0 1,
      .part 8 7 8241, .part 8 8 8241, .part 8 8 8241, .part 6 3 49, .part 6 3 49, .part 11 5 8241,
      .part 11 5 8241, .small 0 1, .part 8 7 8241, .part 8 8 8241, .small 0 1, .part 8 7 8241,
      .part 8 8 8241, .part 8 8 8241, .small 0 1, .small 0 1, .part 8 7 8241, .part 8 7 8241,
      .part 6 3 49, .part 11 5 8241, .part 8 8 8241, .part 6 3 49, .part 11 5 8241, .part 8 8 8241,
      .part 8 8 8241, .part 6 3 49, .part 6 3 49, .part 11 5 8241, .part 11 5 8241, .small 0 1,
      .part 8 7 8241, .part 8 8 8241, .small 0 1, .part 8 7 8241, .part 8 8 8241, .part 8 8 8241]⟩,
  ⟨6, 8749002899132047697490124700559722777608201728185624620503157068255248960043543601279006112569364752,
    1184272, 51539607552, .between 2 3, [
      .part 8 8 8241, .part 8 7 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241,
      .part 8 7 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241,
      .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241,
      .part 8 7 8241, .part 8 7 8241, .part 11 5 8241, .part 11 5 8241, .part 8 7 8241,
      .part 8 7 8241, .part 11 5 8241, .part 11 5 8241]⟩,
  ⟨6, 8749002899132047697490124700559722777608201728185624620503157068255248960043543601279006112569364752,
    1184272, 17179869184, .between 1 3, [
      .earlier 7 15 5517840 false, .small 0 1, .part 6 3 49, .small 0 1, .small 0 1, .small 0 1,
      .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .part 6 3 49,
      .part 6 3 49, .part 6 3 49]⟩,
  ⟨5, 115792089237316195423570985008687907853269984665640564039457584007913129644304,
    139808, 17179869184, .between 1 3, [
      .earlier 7 6 274960 false, .earlier 7 8 274960 false, .earlier 7 10 274960 false,
      .earlier 7 11 274960 false, .earlier 7 13 5517840 false, .earlier 7 14 274960 false,
      .earlier 7 16 5517840 false, .earlier 7 14 274960 false, .earlier 7 16 5517840 false,
      .earlier 7 11 274960 false, .earlier 7 13 5517840 false, .earlier 7 11 274960 false,
      .earlier 7 13 5517840 false, .earlier 7 14 274960 false, .earlier 7 16 5517840 false,
      .part 8 8 8211, .part 8 8 8211, .small 0 1, .part 11 5 13313, .small 0 1, .small 0 1,
      .part 11 5 13313, .small 0 1, .part 8 8 8241, .part 8 8 8241, .part 6 0 16403, .small 0 1,
      .small 0 1, .part 6 0 16403, .small 0 1, .small 0 1, .part 8 8 8241, .part 8 8 8241,
      .part 8 8 8211, .part 8 8 8211, .part 6 0 16403, .small 0 1, .small 0 1, .part 11 5 13313,
      .small 0 1, .part 6 0 16403, .small 0 1, .small 0 1, .part 11 5 13313, .small 0 1]⟩]

/-- The windows up to chunk 7 of the certificate for weight 4. -/
def known4_7 : List (List State) := known4_6 ++ [lines4_7.map Line.state]

/-- Chunk 7 of the certificate for weight 4 passes the check. -/
theorem check4_7 : chunkOK 4 parts known4_6 [] lines4_7 = true := by
  decide +kernel

/-- Lines 151 to 171 of the certificate for weight 4. -/
def lines4_8 : List Line := [
  ⟨5, 115792089237316195423570985008687907853269984665640564044179950490782774858000,
    139536, 85899345920, .between 2 4, [
      .part 0 10 16402, .small 0 2, .part 6 0 16402, .small 1 2, .small 1 2, .part 6 0 16402,
      .part 6 0 16402, .part 6 0 16402, .part 6 0 16402, .small 1 2, .small 1 2, .small 1 2,
      .small 1 2, .part 6 0 16402, .part 6 0 16402, .part 8 7 4131, .part 8 7 4131,
      .part 10 4 12306, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306, .part 8 7 4131,
      .part 8 7 4131]⟩,
  ⟨5, 1968465517034375733576846075449204972247885378653515834435025566738273009668368,
    69888, 17179869184, .between 2 3, [
      .part 11 5 12306, .part 11 6 291, .part 11 6 306, .part 11 6 291, .part 11 6 291,
      .part 11 6 306, .part 11 6 306, .part 11 6 306, .part 11 6 306, .part 11 6 291,
      .part 11 6 291, .part 11 6 291, .part 11 6 291, .part 11 6 306, .part 11 6 306]⟩,
  ⟨6, 139984046386112763159842111001044801757925044283910743625682824399976307838368077400713294789119840528,
    1122560, 17179869184, .between 2 3, [
      .part 8 8 12306, .part 8 7 4131, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131,
      .part 8 7 4131, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306,
      .part 10 4 12306, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131, .part 8 7 4131,
      .part 8 7 4131, .part 8 7 4131, .part 8 7 4131, .part 10 4 12306, .part 10 4 12306,
      .part 10 4 12306]⟩,
  ⟨5, 115792089237316195423570985008687907853269984665640564044179950490782774858000,
    139536, 17179869184, .between 1 4, [
      .earlier 8 0 274960 false, .small 0 1, .small 0 1, .small 1 1, .small 1 1,
      .earlier 8 1 274960 false, .earlier 8 2 5517840 false, .earlier 8 1 274960 false,
      .earlier 8 2 5517840 false, .small 1 1, .small 1 1, .small 1 1, .small 1 1,
      .earlier 8 1 274960 false, .earlier 8 2 5517840 false, .part 11 5 12306, .part 11 5 12306,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 11 5 12306,
      .part 11 5 12306]⟩,
  ⟨5, 115792089237316195423570985008687907853269984665640564044179950490782774858000,
    139536, 0, .between 1 2, [
      .earlier 8 3 274960 false, .part 6 3 18, .small 0 1, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 8 7 4146, .small 0 1, .small 0 1, .part 8 7 4146, .small 0 1, .small 0 1,
      .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18,
      .part 8 7 4146, .small 0 1, .small 0 1, .part 6 3 18, .part 6 3 18, .part 8 7 4146,
      .part 8 7 4146]⟩,
  ⟨5, 115792089237316195524004612774874801468439190345127173047800029642729921188112,
    135440, 17179869184, .around 3, [
      .part 11 7 8241, .part 6 3 49, .part 8 7 12306, .part 11 7 8241, .part 11 7 8241,
      .part 8 7 4131, .part 6 3 35, .part 11 7 8241, .part 11 7 8241, .part 6 3 49, .part 6 3 49,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 4131, .part 6 3 35, .part 11 7 8241,
      .part 8 7 4131, .part 6 3 35, .part 11 7 8241, .part 11 7 8241, .part 8 7 4131,
      .part 8 7 4131, .part 6 3 35, .part 6 3 35, .part 6 3 49, .part 8 7 12306, .part 11 7 8241,
      .part 6 3 49, .part 8 7 12306, .part 11 7 8241, .part 11 7 8241, .part 6 3 49, .part 6 3 49,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 4131, .part 6 3 35, .part 11 7 8241,
      .part 8 7 4131, .part 6 3 35, .part 11 7 8241, .part 11 7 8241]⟩,
  ⟨5, 115792089237316195524004612774874801468439190345127173047800029642729921188112,
    135440, 0, .between 1 2, [
      .earlier 8 5 274960 false, .part 6 3 18, .part 8 7 8241, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .small 0 1, .part 8 7 8241, .part 8 7 8241, .small 0 1, .part 8 7 8241,
      .part 8 7 8241, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .small 0 1, .part 8 7 8241, .part 8 7 8241]⟩,
  ⟨5, 1968465517034375322200706745147694455806334937846512730211219567265754355077392,
    74000, 147573952675575758848, .between 1 3, [
      .part 8 8 12306, .part 11 5 12306, .part 8 7 12306, .part 11 5 12306, .part 8 7 12306,
      .part 8 7 12306, .part 11 5 12306, .part 11 5 12306, .part 8 7 12306]⟩,
  ⟨5, 476252863033081511778754399384992355320642899419182048779887404930109087701537040,
    4112, 85899345920, .between 1 3, [
      .part 10 4 12306, .part 11 6 306, .part 11 6 786, .part 11 6 306, .part 11 6 786,
      .part 11 6 786, .part 11 6 306, .part 11 6 306, .part 11 6 786]⟩,
  ⟨5, 1968465517034375322200706745147694455806334937846512730211219567265754355077392,
    74000, 85899345920, .between 2 3, [
      .earlier 8 7 274960 false, .part 11 11 16402, .part 11 11 16402, .part 5 13 16402,
      .part 11 11 16402, .earlier 8 8 274960 false, .part 11 11 16402, .earlier 8 8 274960 false,
      .part 11 11 16402, .part 5 13 16402, .part 11 11 16402, .part 5 13 16402, .part 11 11 16402,
      .earlier 8 8 274960 false, .part 11 11 16402]⟩,
  ⟨5, 1968465517034375322200706745147694455806334937846512730211219567265754355077392,
    74000, 17179869184, .between 1 4, [
      .earlier 8 9 274960 false, .small 0 1, .part 10 5 65, .part 5 13 16433, .small 0 1,
      .part 10 5 65, .part 10 5 65, .part 10 5 65, .part 10 5 65, .part 5 13 16433, .small 0 1,
      .part 5 13 16433, .small 0 1, .part 10 5 65, .part 10 5 65]⟩,
  ⟨5, 1968465517034375322200706745147694455806334937846512730211219567265754355077392,
    74000, 0, .between 1 2, [
      .earlier 8 10 274960 false, .part 6 3 18, .small 0 1, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 8 7 4146, .small 0 1, .small 0 1, .part 8 7 4146, .small 0 1, .small 0 1,
      .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18,
      .part 8 7 4146, .small 0 1, .small 0 1]⟩,
  ⟨6, 34175792574734561318436139387950150029066843342715132583817858886311126441105921113231960261529872,
    1188112, 2535301201046754613541090623488, .between 2 3, [
      .part 8 8 12306, .part 8 7 4131, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131,
      .part 10 4 12306, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306, .part 8 7 4131,
      .part 8 7 4131, .part 8 7 4131, .part 8 7 4131, .part 10 4 12306, .part 10 4 12306,
      .part 8 7 4131, .part 8 7 4131, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306,
      .part 10 4 12306, .part 8 7 4131, .part 8 7 4131]⟩,
  ⟨6, 34175792574734561318436139387950150029066843342715132583817858886311126441105921113231960261529872,
    1188112, 2535301201046754613506730885120, .between 1 3, [
      .earlier 8 12 5517840 false, .part 2 2 20499, .part 4 3 20529, .part 2 2 20499,
      .part 2 2 20499, .part 4 3 20529, .part 4 3 20529, .part 4 3 20529, .part 4 3 20529,
      .part 2 2 20499, .part 2 2 20499, .part 2 2 20499, .part 2 2 20499, .part 4 3 20529,
      .part 4 3 20529, .part 11 5 12306, .part 11 5 12306, .part 8 7 12306, .part 8 7 12306,
      .part 8 7 12306, .part 8 7 12306, .part 11 5 12306, .part 11 5 12306]⟩,
  ⟨6, 140018222178687497721632863072431764675668875404388720903020007256543168845437726734048806922136588560,
    69904, 590295810513324474368, .around 3, [
      .part 8 8 12306, .part 8 7 12306, .part 10 4 12306, .part 8 8 12306, .part 8 8 12306,
      .part 11 5 12306, .part 8 7 4131, .part 8 8 12306, .part 8 8 12306, .part 8 7 12306,
      .part 8 7 12306, .part 10 4 12306, .part 10 4 12306, .part 11 5 12306, .part 8 7 4131,
      .part 8 8 12306, .part 11 5 12306, .part 8 7 4131, .part 8 8 12306, .part 8 8 12306,
      .part 11 5 12306, .part 11 5 12306, .part 8 7 4131, .part 8 7 4131, .part 8 7 12306,
      .part 10 4 12306, .part 8 8 12306, .part 8 7 12306, .part 10 4 12306, .part 8 8 12306,
      .part 8 8 12306, .part 8 7 12306, .part 8 7 12306, .part 10 4 12306, .part 10 4 12306,
      .part 11 5 12306, .part 8 7 4131, .part 8 8 12306, .part 11 5 12306, .part 8 7 4131,
      .part 8 8 12306, .part 8 8 12306]⟩,
  ⟨7, 161390617380431822689444998887630345626001537286322869654855250610810574077081884674138486608955789942431392007666536720,
    16912656, 590295810547684212736, .between 2 3, [
      .part 8 8 12306, .part 8 7 4131, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131,
      .part 8 7 4131, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306,
      .part 10 4 12306, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131, .part 8 7 4131,
      .part 8 7 4131, .part 8 7 4131, .part 8 7 4131, .part 10 4 12306, .part 10 4 12306,
      .part 10 4 12306]⟩,
  ⟨7, 161390617380431822689444998887630345626001537286322869654855250610810574077081884674138486608955789942431392007666536720,
    16912656, 590295810513324474368, .between 1 3, [
      .earlier 8 15 106181136 false, .part 11 5 12306, .part 8 7 12306, .part 11 5 12306,
      .part 11 5 12306, .part 11 5 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 11 5 12306, .part 11 5 12306,
      .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 8 7 12306,
      .part 8 7 12306, .part 8 7 12306]⟩,
  ⟨6, 8783178691706782380225250811966502544319489882715798053976070020924180827722569189097197459516428560,
    69904, 590295810513324474368, .around 3, [
      .part 8 8 12306, .part 8 7 12306, .part 10 4 12306, .part 8 8 12306, .part 8 8 12306,
      .part 11 5 12306, .part 8 7 4131, .part 8 8 12306, .part 8 8 12306, .part 8 7 12306,
      .part 8 7 12306, .part 10 4 12306, .part 10 4 12306, .part 11 5 12306, .part 8 7 4131,
      .part 8 8 12306, .part 11 5 12306, .part 8 7 4131, .part 8 8 12306, .part 8 8 12306,
      .part 11 5 12306, .part 11 5 12306, .part 8 7 4131, .part 8 7 4131, .part 8 7 12306,
      .part 10 4 12306, .part 8 8 12306, .part 8 7 12306, .part 10 4 12306, .part 8 8 12306,
      .part 8 8 12306, .part 8 7 12306, .part 8 7 12306, .part 10 4 12306, .part 10 4 12306,
      .part 11 5 12306, .part 8 7 4131, .part 8 8 12306, .part 11 5 12306, .part 8 7 4131,
      .part 8 8 12306, .part 8 8 12306]⟩,
  ⟨7, 41315998049390537434503489930739896771534101130315434641007303740885834703845664042042522207924339007989007147486624616720,
    16912656, 590295810547684212736, .between 2 3, [
      .part 8 8 12306, .part 8 7 4131, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131,
      .part 8 7 4131, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306,
      .part 10 4 12306, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131, .part 8 7 4131,
      .part 8 7 4131, .part 8 7 4131, .part 8 7 4131, .part 10 4 12306, .part 10 4 12306,
      .part 10 4 12306]⟩,
  ⟨7, 41315998049390537434503489930739896771534101130315434641007303740885834703845664042042522207924339007989007147486624616720,
    16912656, 590295810513324474368, .between 1 3, [
      .earlier 8 18 106181136 false, .part 11 5 12306, .part 8 7 12306, .part 11 5 12306,
      .part 11 5 12306, .part 11 5 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 11 5 12306, .part 11 5 12306,
      .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 8 7 12306,
      .part 8 7 12306, .part 8 7 12306]⟩,
  ⟨6, 34175792574734561318436139387950150029066843342715132583817858886311126441105921113231960261529872,
    1188112, 590295810513324474368, .between 3 5, [
      .earlier 8 13 5517840 false, .small 0 5, .small 0 5, .earlier 8 14 5517840 false,
      .earlier 8 16 106181136 false, .earlier 8 17 5517840 false, .earlier 8 19 106181136 false,
      .earlier 8 17 5517840 false, .earlier 8 19 106181136 false, .earlier 8 14 5517840 false,
      .earlier 8 16 106181136 false, .earlier 8 14 5517840 false, .earlier 8 16 106181136 false,
      .earlier 8 17 5517840 false, .earlier 8 19 106181136 false, .part 8 8 12306, .part 8 8 12306,
      .part 8 8 12306, .part 8 8 12306, .part 8 8 12306, .part 8 8 12306, .part 8 8 12306,
      .part 8 8 12306]⟩]

/-- The windows up to chunk 8 of the certificate for weight 4. -/
def known4_8 : List (List State) := known4_7 ++ [lines4_8.map Line.state]

/-- Chunk 8 of the certificate for weight 4 passes the check. -/
theorem check4_8 : chunkOK 4 parts known4_7 [] lines4_8 = true := by
  decide +kernel

/-- Lines 172 to 189 of the certificate for weight 4. -/
def lines4_9 : List Line := [
  ⟨6, 34175792574734561318436139387950150029066843342715132583817858886311126441105921113231960261529872,
    1188112, 154618822656, .between 2 5, [
      .earlier 8 20 5517840 false, .part 3 6 37, .part 2 2 20498, .part 3 6 37, .part 3 6 37,
      .part 3 6 37, .part 2 2 20498, .part 2 2 20498, .part 2 2 20498, .part 2 2 20498,
      .part 2 2 20498, .part 2 2 20498, .part 3 6 37, .part 3 6 37, .part 3 6 37, .part 3 6 37,
      .part 3 6 37, .part 3 6 37, .part 2 2 20498, .part 2 2 20498, .part 2 2 20498,
      .part 10 4 12306, .part 10 4 12306, .part 8 7 4131, .part 8 7 4131]⟩,
  ⟨6, 34175792574734561318436139387950150029066843342715132583817858886311126441105921113231960261529872,
    1188112, 17179869184, .between 1 5, [
      .earlier 9 0 5517840 false, .part 5 11 20498, .part 5 0 81, .part 5 11 20498,
      .part 5 11 20498, .part 5 11 20498, .part 5 0 81, .part 5 0 81, .part 5 0 81, .part 5 0 81,
      .part 5 0 81, .part 5 0 81, .part 5 11 20498, .part 5 11 20498, .part 5 11 20498,
      .part 5 11 20498, .part 5 11 20498, .part 5 11 20498, .part 5 0 81, .part 5 0 81,
      .part 5 0 81, .part 8 7 12306, .part 8 7 12306, .part 11 5 12306, .part 11 5 12306]⟩,
  ⟨6, 34175792574734561318436139387950150029066843342715132583817858886311126441105921113231960261529872,
    1188112, 0, .between 1 2, [
      .earlier 9 1 5517840 false, .part 6 3 18, .small 0 1, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .part 8 7 4146, .small 0 1, .small 0 1, .small 0 1,
      .part 8 7 4146, .small 0 1, .small 0 1, .small 0 1, .part 6 3 18, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 8 7 4146,
      .small 0 1, .small 0 1, .small 0 1, .part 6 3 18, .part 6 3 18, .part 8 7 4146,
      .part 8 7 4146]⟩,
  ⟨5, 115792089237316195423570985008687907853269984665640564039457584007913129644304,
    139808, 0, .between 1 2, [
      .earlier 7 17 274960 false, .earlier 8 4 274960 false, .earlier 8 4 274720 false,
      .earlier 8 6 274960 false, .earlier 8 11 274960 false, .earlier 9 2 5517840 false,
      .earlier 8 6 271120 false, .earlier 8 11 274720 false, .earlier 9 2 5517600 false,
      .earlier 8 6 271120 false, .earlier 8 11 274720 false, .earlier 9 2 5517600 false,
      .earlier 8 6 274960 false, .earlier 8 11 274960 false, .earlier 9 2 5517840 false,
      .earlier 8 6 274960 false, .earlier 8 11 274960 false, .earlier 9 2 5517840 false,
      .earlier 8 6 271120 false, .earlier 8 11 274720 false, .earlier 9 2 5517600 false,
      .part 11 5 12306, .small 0 2, .part 11 5 12306, .small 0 2, .part 11 5 12321, .small 0 1,
      .part 11 5 8241, .part 11 5 9217, .small 0 1, .part 11 5 12321, .small 0 1, .part 11 5 8241,
      .part 11 5 9217, .small 0 1, .part 10 4 12321, .part 6 0 16417, .part 10 4 12321,
      .part 6 0 16417, .part 10 4 12306, .part 6 0 16402, .part 10 4 8211, .small 0 1, .small 0 1,
      .part 10 4 12306, .part 6 0 16402, .part 10 4 8211, .small 0 1, .small 0 1, .part 6 0 16433,
      .part 6 0 16433, .part 6 0 16417, .part 10 4 12321, .part 10 4 12321, .part 6 0 16417,
      .part 6 0 16417, .part 10 4 12321, .part 10 4 12321, .part 6 0 16417, .part 6 0 16434,
      .part 6 0 16434, .part 6 0 16419, .part 11 5 12306, .part 11 5 12306, .small 0 2,
      .part 6 0 16419, .part 11 5 12306, .part 11 5 12306, .small 0 2, .part 6 0 16402,
      .part 10 4 12306, .part 10 4 12306, .part 6 0 16402, .part 6 0 16403, .part 11 5 12321,
      .part 11 5 12321, .small 0 1, .part 10 4 8211, .part 10 4 8211, .part 11 5 8241, .small 0 1,
      .part 11 5 8241, .part 11 5 9217, .small 0 1, .part 6 0 16402, .part 10 4 12306,
      .part 10 4 12306, .part 6 0 16402, .part 6 0 16403, .part 11 5 12321, .part 11 5 12321,
      .small 0 1, .part 10 4 8211, .part 10 4 8211, .part 11 5 8241, .small 0 1, .part 11 5 8241,
      .part 11 5 9217, .small 0 1, .part 10 4 8211, .part 10 4 8211, .part 10 4 12306,
      .part 11 5 12306, .part 10 4 12306, .part 11 5 12306, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 12306, .part 11 5 12306, .part 10 4 12306, .part 11 5 12306, .part 10 4 12321,
      .part 11 5 12321, .part 10 4 12321, .part 11 5 12321, .part 11 5 8241, .part 11 5 8241,
      .part 10 4 12321, .part 11 5 12321, .part 10 4 12321, .part 11 5 12321, .part 11 5 8241,
      .part 11 5 8241]⟩,
  ⟨4, 4368,
    8736, 0, .neighbour, [
      .earlier 3 6 274960 false, .earlier 9 3 274960 false]⟩,
  ⟨6, 115792089237316195429848086744074588617105774088848249798373053286443959451920,
    1188368, 120259084288, .around 1, [
      .small 0 1, .part 3 6 21, .small 0 1, .small 0 1, .small 0 1, .part 3 6 21, .small 0 1,
      .small 33 0, .small 0 1, .part 3 6 21, .small 33 0, .part 3 6 21, .small 0 1, .small 33 0]⟩,
  ⟨6, 34175792574734561318436139387950150029073120444450518907769771499244363842945808739819770555138320,
    1188368, 590295810616403689472, .around 5, [
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .part 7 2 152624, .part 7 2 152624, .part 8 0 9269, .part 8 0 9269, .part 8 0 9269,
      .part 8 0 9269, .part 7 2 152624, .part 7 2 152624]⟩,
  ⟨6, 34175792574734561318436139387950150029073120444450518907769771499244363842945808739819770555138320,
    1188368, 257698037760, .between 2 5, [
      .earlier 9 6 5517840 false, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5, .small 0 5,
      .small 0 5, .part 1 11 214274, .part 1 11 275714, .part 1 11 214274, .part 1 11 275714,
      .part 1 3 262949, .part 1 3 197669, .part 1 3 262949, .part 1 3 197669, .part 5 12 4866,
      .part 5 12 4866, .part 7 11 275713, .part 7 11 275713, .part 5 12 4866, .part 8 7 13314,
      .part 1 3 262949, .part 1 3 197669, .part 5 11 5168, .part 5 11 4928, .part 1 11 214274,
      .part 1 11 275714, .part 5 12 4866, .part 8 7 13314, .part 1 3 262949, .part 1 3 197669,
      .part 5 11 5168, .part 5 11 4928, .part 1 11 214274, .part 1 11 275714]⟩,
  ⟨6, 34175792574734561318436139387950150029073120444450518907769771499244363842945808739819770555138320,
    1188368, 120259084288, .between 1 5, [
      .earlier 9 7 5517840 false, .small 0 1, .part 5 0 81, .small 0 1, .part 5 0 81, .part 5 0 81,
      .small 0 1, .small 0 1, .part 5 0 81]⟩,
  ⟨8, 762145642166990290864648391612071384962047139809937804838706367394900740209297544760734522529467861452982817843780825490860097928776571158800,
    285286928, 3802951802898297493867831754752, .between 4 6, [
      .part 10 3 5391873, .part 1 4 214529, .part 1 11 275969, .part 1 4 214529, .part 1 4 214529,
      .part 1 11 275969, .part 1 11 275969, .part 1 11 275969, .part 1 11 275969, .part 1 4 214529,
      .part 1 4 214529, .part 1 4 214529, .part 1 4 214529, .part 1 11 275969, .part 1 11 275969]⟩,
  ⟨8, 762145642166990290864648391612071384962047139809937804838706367394900740209297544760734522529467861452982817843780825490860097928776571158800,
    285286928, 3802951801717705873150420451328, .between 2 6, [
      .earlier 9 9 1985229328 false, .part 0 6 270433, .part 0 9 148993, .part 0 6 270433,
      .part 0 6 270433, .part 0 9 148993, .part 0 9 148993, .part 0 9 148993, .part 0 9 148993,
      .part 0 6 270433, .part 0 6 270433, .part 0 6 270433, .part 0 6 270433, .part 0 9 148993,
      .part 0 9 148993]⟩,
  ⟨8, 762145642166990290864648391612071384962047139809937804838706367394900740209297544760734522529467861452982817843780825490860097928776571158800,
    285286928, 3802951801717705872875542544384, .between 1 6, [
      .earlier 9 10 1985229328 false, .small 0 1, .part 5 0 97, .part 1 4 214785, .small 0 1,
      .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 1 4 214785, .small 0 1,
      .part 1 4 214785, .small 0 1, .part 5 0 97, .part 5 0 97]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022758187896226655990903083117346084837518213392,
    17965584, 3802951801717705872875542544384, .between 4 5, [
      .part 3 1 2184240, .part 1 3 197653, .small 0 5, .part 1 3 197653, .part 1 3 197653,
      .part 1 4 214529, .earlier 9 11 1985229328 false, .part 1 4 214529,
      .earlier 9 11 1985229328 false, .part 1 3 197653, .part 1 3 197653, .part 1 3 197653,
      .part 1 3 197653, .part 1 4 214529, .earlier 9 11 1985229328 false]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022758187896226655990903083117346084837518213392,
    17965584, 1267650601261247069882136133632, .between 3 5, [
      .earlier 9 12 106181136 false, .part 1 3 262933, .small 0 5, .part 1 3 262933,
      .part 1 3 262933, .part 1 4 275969, .earlier 9 11 1985167888 false, .part 1 4 275969,
      .earlier 9 11 1985167888 false, .part 1 3 262933, .part 1 3 262933, .part 1 3 262933,
      .part 1 3 262933, .part 1 4 275969, .earlier 9 11 1985167888 false]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022758187896226655990903083117346084837518213392,
    17965584, 1267650600670951259523430481920, .between 2 5, [
      .earlier 9 13 106181136 false, .part 0 5 262677, .part 0 6 266322, .part 0 5 262677,
      .part 0 5 262677, .part 0 6 266322, .part 0 6 266322, .part 0 6 266322, .part 0 6 266322,
      .part 0 5 262677, .part 0 5 262677, .part 0 5 262677, .part 0 5 262677, .part 0 6 266322,
      .part 0 6 266322]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022758187896226655990903083117346084837518213392,
    17965584, 1267650600670951259385991528448, .between 1 5, [
      .earlier 9 14 106181136 false, .part 3 6 21, .small 0 1, .part 3 6 21, .part 3 6 21,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .part 3 6 21, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .small 0 1, .small 0 1]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409621934436277535533296930191865993617148767083754479803355365648,
    17895952, 442721857889288323072, .between 3 4, [
      .part 5 11 9024, .part 12 3 52, .small 0 3, .part 12 3 52, .part 12 3 52, .part 12 3 52,
      .part 7 1 152384, .part 7 1 156480, .small 0 3, .part 7 1 152384, .part 7 1 156480,
      .small 0 3, .part 12 3 52, .part 12 3 52, .part 12 3 52, .part 12 3 52, .part 12 3 52,
      .part 12 3 52, .part 7 1 152384, .part 7 1 156480, .small 0 3]⟩,
  ⟨8, 2977131414714805823690660749208408920215827352861724472735644012171088793233490337556658585535381919562981622145413587721980771357496967440,
    286331408, 442721857889288323072, .between 3 4, [
      .part 5 11 9024, .part 12 3 52, .small 0 3, .part 12 3 52, .part 12 3 52, .part 12 3 52,
      .part 12 3 52, .part 7 1 152384, .part 7 1 156480, .small 0 3, .small 0 3, .part 7 1 152384,
      .part 7 1 156480, .small 0 3, .small 0 3, .part 12 3 52, .part 12 3 52, .part 12 3 52,
      .part 12 3 52, .part 12 3 52, .part 12 3 52, .part 12 3 52, .part 12 3 52, .part 7 1 152384,
      .part 7 1 156480, .small 0 3, .small 0 3]⟩]

/-- The windows up to chunk 9 of the certificate for weight 4. -/
def known4_9 : List (List State) := known4_8 ++ [lines4_9.map Line.state]

/-- Chunk 9 of the certificate for weight 4 passes the check. -/
theorem check4_9 : chunkOK 4 parts known4_8 [] lines4_9 = true := by
  decide +kernel

/-- Lines 190 to 213 of the certificate for weight 4. -/
def lines4_10 : List Line := [
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022758187896226655990903083117346084837518213392,
    17965584, 442721857889288323072, .between 3 4, [
      .earlier 9 15 106181136 false, .earlier 9 16 106181136 false, .earlier 9 16 106119696 false,
      .part 7 9 132117, .part 6 2 144897, .earlier 9 17 1985229328 false, .part 7 9 131861,
      .part 6 4 143457, .earlier 9 17 1985167888 false, .part 7 9 131861, .part 6 4 143457,
      .earlier 9 17 1985167888 false, .part 7 9 132117, .part 6 2 144897,
      .earlier 9 17 1985229328 false, .part 7 9 132117, .part 6 2 144897,
      .earlier 9 17 1985229328 false, .part 7 9 131861, .part 6 4 143457,
      .earlier 9 17 1985167888 false, .part 7 2 152624, .part 7 2 156720, .small 0 3,
      .part 7 2 152624, .part 7 2 156720, .small 0 3, .part 8 0 9269, .part 8 0 9270, .small 0 3,
      .part 8 0 9269, .part 8 0 9270, .small 0 3, .part 8 0 9269, .part 8 0 9269, .part 7 2 152624,
      .part 8 0 9270, .part 7 2 152624, .part 7 2 156720, .small 0 3, .part 8 0 9269,
      .part 8 0 9269, .part 7 2 152624, .part 8 0 9270, .part 7 2 152624, .part 7 2 156720,
      .small 0 3]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022780488641425186614044618835618733199024193808,
    17899792, 3802951801717705872875542544384, .between 4 5, [
      .part 2 12 1200960, .part 1 3 197653, .part 2 13 201300, .part 1 3 197653, .part 1 3 197653,
      .part 2 13 201300, .part 2 13 201300, .part 2 13 201300, .part 2 13 201300, .part 1 3 197653,
      .part 1 3 197653, .part 1 3 197653, .part 1 3 197653, .part 2 13 201300, .part 2 13 201300]⟩,
  ⟨8, 762145642166990290864648391612071384961915904766450824092161314985662017794349960752401542264170516535447913771525327441771277003302333579536,
    285282576, 1267650602441838690874425344000, .between 3 6, [
      .part 10 3 5387777, .part 1 4 275969, .part 1 11 214529, .part 1 4 275969, .part 1 4 275969,
      .part 1 11 214529, .part 1 11 214529, .part 1 11 214529, .part 1 11 214529, .part 1 4 275969,
      .part 1 4 275969, .part 1 4 275969, .part 1 4 275969, .part 1 11 214529, .part 1 11 214529]⟩,
  ⟨8, 762145642166990290864648391612071384961915904766450824092161314985662017794349960752401542264170516535447913771525327441771277003302333579536,
    285282576, 1267650601261247070157014040576, .between 2 6, [
      .earlier 10 2 1985229328 false, .part 0 6 204897, .part 0 9 144897, .part 0 6 204897,
      .part 0 6 204897, .part 0 9 144897, .part 0 9 144897, .part 0 9 144897, .part 0 9 144897,
      .part 0 6 204897, .part 0 6 204897, .part 0 6 204897, .part 0 6 204897, .part 0 9 144897,
      .part 0 9 144897]⟩,
  ⟨8, 762145642166990290864648391612071384961915904766450824092161314985662017794349960752401542264170516535447913771525327441771277003302333579536,
    285282576, 1267650601261247069882136133632, .between 1 6, [
      .earlier 10 3 1985229328 false, .small 0 1, .part 5 0 97, .part 1 4 276225, .small 0 1,
      .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 1 4 276225, .small 0 1,
      .part 1 4 276225, .small 0 1, .part 5 0 97, .part 5 0 97]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022780488641425186614044618835618733199024193808,
    17899792, 1267650601261247069882136133632, .between 3 5, [
      .earlier 10 1 106181136 false, .part 1 3 262933, .small 0 5, .part 1 3 262933,
      .part 1 3 262933, .part 1 4 275969, .earlier 10 4 1985229328 false, .part 1 4 275969,
      .earlier 10 4 1985229328 false, .part 1 3 262933, .part 1 3 262933, .part 1 3 262933,
      .part 1 3 262933, .part 1 4 275969, .earlier 10 4 1985229328 false]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022780488641425186614044618835618733199024193808,
    17899792, 1267650600670951259523430481920, .between 2 5, [
      .earlier 10 5 106181136 false, .part 0 5 197141, .part 0 6 200786, .part 0 5 197141,
      .part 0 5 197141, .part 0 6 200786, .part 0 6 200786, .part 0 6 200786, .part 0 6 200786,
      .part 0 5 197141, .part 0 5 197141, .part 0 5 197141, .part 0 5 197141, .part 0 6 200786,
      .part 0 6 200786]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022780488641425186614044618835618733199024193808,
    17899792, 1267650600670951259385991528448, .between 1 5, [
      .earlier 10 6 106181136 false, .part 3 6 21, .small 0 1, .part 3 6 21, .part 3 6 21,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .part 3 6 21, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .small 0 1, .small 0 1]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022780488641425186614044618835618733199024193808,
    17899792, 442721857889288323072, .between 3 4, [
      .earlier 10 7 106181136 false, .part 5 11 4928, .part 5 11 5168, .part 5 11 4928,
      .part 5 11 4928, .part 5 11 4928, .part 5 11 5168, .part 5 11 5168, .part 5 11 5168,
      .part 5 11 5168, .part 5 11 5168, .part 5 11 5168, .part 5 11 4928, .part 5 11 4928,
      .part 5 11 4928, .part 5 11 4928, .part 5 11 4928, .part 5 11 4928, .part 5 11 5168,
      .part 5 11 5168, .part 5 11 5168]⟩,
  ⟨9, 14059105607947488696283118907232112984331784752020407949948167757942713994767351806403228048513957918874221813023449551116475513171851017306312421276876131008784,
    4580184080, 147573953122252357632, .between 3 6, [
      .part 3 3 221476, .part 1 4 275969, .part 1 11 214529, .part 1 4 275969, .part 1 4 275969,
      .part 1 4 275969, .part 1 11 214529, .part 1 11 214529, .part 1 11 214529, .part 1 11 214529,
      .part 1 11 214529, .part 1 11 214529, .part 1 4 275969, .part 1 4 275969, .part 1 4 275969,
      .part 1 4 275969, .part 1 4 275969, .part 1 4 275969, .part 1 11 214529, .part 1 11 214529,
      .part 1 11 214529]⟩,
  ⟨9, 14059105607947488696283118907232112984331784752020407949948167757942713994767351806403228048513957918874221813023449551116475513171851017306312421276876131008784,
    4580184080, 147573952847374450688, .between 1 6, [
      .earlier 10 9 36344967696 false, .small 0 1, .part 5 0 97, .part 1 4 214785,
      .part 1 4 276481, .small 0 1, .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 5 0 97,
      .part 5 0 97, .part 5 0 97, .part 1 4 214785, .part 1 4 276481, .small 0 1, .part 1 4 214785,
      .part 1 4 276481, .small 0 1, .part 5 0 97, .part 5 0 97, .part 5 0 97]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423121254721647317433926877630935844754649284035687004411262797388851927344802860791496976,
    286269456, 147573952847374450688, .between 3 5, [
      .part 3 0 202020, .part 1 3 262933, .small 0 5, .part 1 3 262933, .part 1 3 262933,
      .part 1 3 262933, .part 1 4 275969, .part 8 0 5175, .earlier 10 10 36344967696 false,
      .part 1 4 275969, .part 8 0 5175, .earlier 10 10 36344967696 false, .part 1 3 262933,
      .part 1 3 262933, .part 1 3 262933, .part 1 3 262933, .part 1 3 262933, .part 1 3 262933,
      .part 1 4 275969, .part 8 0 5175, .earlier 10 10 36344967696 false]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423121254721647317433926877630935844754649284035687004411262797388851927344802860791496976,
    286269456, 147573952709935497216, .between 1 5, [
      .earlier 10 11 1985229328 false, .part 3 6 21, .small 0 1, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .small 0 1, .part 1 3 197655, .small 0 1, .small 0 1, .part 1 3 197655,
      .small 0 1, .part 3 6 21, .part 3 6 21, .part 3 6 21, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .small 0 1, .part 1 3 197655, .small 0 1]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022780488641425186614044618835618733199024193808,
    17899792, 147573952709935497216, .between 2 4, [
      .earlier 10 8 106181136 false, .small 0 2, .small 0 2, .part 1 3 197653, .part 1 4 214529,
      .earlier 10 12 1985229328 false, .part 0 5 197141, .part 1 11 275969, .small 0 2,
      .part 0 5 197141, .part 1 11 275969, .small 0 2, .part 1 3 197653, .part 1 4 214529,
      .earlier 10 12 1985229328 false, .part 1 3 197653, .part 1 4 214529,
      .earlier 10 12 1985229328 false, .part 0 5 197141, .part 1 11 275969, .small 0 2]⟩,
  ⟨7, 630432099142347503312339486469666739987523490369887355238992469109458127168625012301059975297184258852110598706037008,
    17899792, 147573952709935497216, .between 2 4, [
      .part 5 12 5122, .small 0 2, .part 10 5 66, .part 1 4 214274, .part 1 4 214530, .small 0 2,
      .part 10 5 66, .part 10 5 66, .part 10 5 66, .part 10 5 66, .part 10 5 66, .part 10 5 66,
      .part 1 4 214274, .part 1 4 214530, .small 0 2, .part 1 4 214274, .part 1 4 214530,
      .small 0 2, .part 10 5 66, .part 10 5 66, .part 10 5 66]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423121254721647317433926877630935844754649284013386259212732174247316209072154499285516560,
    286335248, 3802951801717705872875542544384, .between 4 5, [
      .part 2 12 1200960, .part 1 3 197653, .part 2 13 201300, .part 1 3 197653, .part 1 3 197653,
      .part 1 3 197653, .part 2 13 201300, .part 2 13 201300, .part 2 13 201300, .part 2 13 201300,
      .part 2 13 201300, .part 2 13 201300, .part 1 3 197653, .part 1 3 197653, .part 1 3 197653,
      .part 1 3 197653, .part 1 3 197653, .part 1 3 197653, .part 2 13 201300, .part 2 13 201300,
      .part 2 13 201300]⟩,
  ⟨9, 14059105607947488696283118907232112984331784752020407949948167757942713994767351806403228048513957918874221813023449528815730314641227875770594148628514625028368,
    4580249872, 1267650602441838690874425344000, .between 3 6, [
      .part 10 3 5387777, .part 1 4 275969, .part 1 11 214529, .part 1 4 275969, .part 1 4 275969,
      .part 1 4 275969, .part 1 11 214529, .part 1 11 214529, .part 1 11 214529, .part 1 11 214529,
      .part 1 11 214529, .part 1 11 214529, .part 1 4 275969, .part 1 4 275969, .part 1 4 275969,
      .part 1 4 275969, .part 1 4 275969, .part 1 4 275969, .part 1 11 214529, .part 1 11 214529,
      .part 1 11 214529]⟩,
  ⟨9, 14059105607947488696283118907232112984331784752020407949948167757942713994767351806403228048513957918874221813023449528815730314641227875770594148628514625028368,
    4580249872, 1267650601261247070157014040576, .between 2 6, [
      .earlier 10 16 36344967696 false, .part 0 6 204897, .part 0 9 144897, .part 0 6 204897,
      .part 0 6 204897, .part 0 6 204897, .part 0 9 144897, .part 0 9 144897, .part 0 9 144897,
      .part 0 9 144897, .part 0 9 144897, .part 0 9 144897, .part 0 6 204897, .part 0 6 204897,
      .part 0 6 204897, .part 0 6 204897, .part 0 6 204897, .part 0 6 204897, .part 0 9 144897,
      .part 0 9 144897, .part 0 9 144897]⟩,
  ⟨9, 14059105607947488696283118907232112984331784752020407949948167757942713994767351806403228048513957918874221813023449528815730314641227875770594148628514625028368,
    4580249872, 1267650601261247069882136133632, .between 1 6, [
      .earlier 10 17 36344967696 false, .small 0 1, .part 5 0 97, .part 1 4 214785,
      .part 1 4 276481, .small 0 1, .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 5 0 97,
      .part 5 0 97, .part 5 0 97, .part 1 4 214785, .part 1 4 276481, .small 0 1, .part 1 4 214785,
      .part 1 4 276481, .small 0 1, .part 5 0 97, .part 5 0 97, .part 5 0 97]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423121254721647317433926877630935844754649284013386259212732174247316209072154499285516560,
    286335248, 1267650601261247069882136133632, .between 3 5, [
      .earlier 10 15 1985229328 false, .part 1 3 262933, .small 0 5, .part 1 3 262933,
      .part 1 3 262933, .part 1 3 262933, .part 1 4 275969, .part 8 1 276226,
      .earlier 10 18 36344967696 false, .part 1 4 275969, .part 8 1 276226,
      .earlier 10 18 36344967696 false, .part 1 3 262933, .part 1 3 262933, .part 1 3 262933,
      .part 1 3 262933, .part 1 3 262933, .part 1 3 262933, .part 1 4 275969, .part 8 1 276226,
      .earlier 10 18 36344967696 false]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423121254721647317433926877630935844754649284013386259212732174247316209072154499285516560,
    286335248, 1267650600670951259523430481920, .between 2 5, [
      .earlier 10 19 1985229328 false, .part 0 5 197141, .part 0 6 200786, .part 0 5 197141,
      .part 0 5 197141, .part 0 5 197141, .part 0 6 200786, .part 0 6 200786, .part 0 6 200786,
      .part 0 6 200786, .part 0 6 200786, .part 0 6 200786, .part 0 5 197141, .part 0 5 197141,
      .part 0 5 197141, .part 0 5 197141, .part 0 5 197141, .part 0 5 197141, .part 0 6 200786,
      .part 0 6 200786, .part 0 6 200786]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423121254721647317433926877630935844754649284013386259212732174247316209072154499285516560,
    286335248, 1267650600670951259385991528448, .between 1 5, [
      .earlier 10 20 1985229328 false, .part 3 6 21, .small 0 1, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .small 0 1, .part 1 3 197655, .small 0 1, .small 0 1, .part 1 3 197655,
      .small 0 1, .part 3 6 21, .part 3 6 21, .part 3 6 21, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .small 0 1, .part 1 3 197655, .small 0 1]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423121254721647317433926877630935844754649284013386259212732174247316209072154499285516560,
    286335248, 442721857889288323072, .between 3 4, [
      .earlier 10 21 1985229328 false, .part 5 11 4928, .part 5 11 5168, .part 5 11 4928,
      .part 5 11 4928, .part 5 11 4928, .part 5 11 4928, .part 5 11 5168, .part 5 11 5168,
      .part 5 11 5168, .part 5 11 5168, .part 5 11 5168, .part 5 11 5168, .part 5 11 5168,
      .part 5 11 5168, .part 5 11 4928, .part 5 11 4928, .part 5 11 4928, .part 5 11 4928,
      .part 5 11 4928, .part 5 11 4928, .part 5 11 4928, .part 5 11 4928, .part 5 11 5168,
      .part 5 11 5168, .part 5 11 5168, .part 5 11 5168]⟩,
  ⟨10, 259344723055062059907028923879527637243135566536265266621701199080642790837519762975242004886451961419104441740025710489611984994683089828131040097419575062772659045292499925991696,
    73299660816, 147573953122252357632, .between 3 6, [
      .part 3 3 221476, .part 1 4 275969, .part 1 11 214529, .part 1 4 275969, .part 1 4 275969,
      .part 1 4 275969, .part 1 4 275969, .part 1 11 214529, .part 1 11 214529, .part 1 11 214529,
      .part 1 11 214529, .part 1 11 214529, .part 1 11 214529, .part 1 11 214529,
      .part 1 11 214529, .part 1 4 275969, .part 1 4 275969, .part 1 4 275969, .part 1 4 275969,
      .part 1 4 275969, .part 1 4 275969, .part 1 4 275969, .part 1 4 275969, .part 1 11 214529,
      .part 1 11 214529, .part 1 11 214529, .part 1 11 214529]⟩]

/-- The windows up to chunk 10 of the certificate for weight 4. -/
def known4_10 : List (List State) := known4_9 ++ [lines4_10.map Line.state]

/-- Chunk 10 of the certificate for weight 4 passes the check. -/
theorem check4_10 : chunkOK 4 parts known4_9 [] lines4_10 = true := by
  decide +kernel

/-- Lines 214 to 230 of the certificate for weight 4. -/
def lines4_11 : List Line := [
  ⟨10, 259344723055062059907028923879527637243135566536265266621701199080642790837519762975242004886451961419104441740025710489611984994683089828131040097419575062772659045292499925991696,
    73299660816, 147573952847374450688, .between 1 6, [
      .earlier 10 23 654820258320 false, .small 0 1, .part 5 0 97, .part 1 4 214785,
      .part 1 4 215041, .part 1 4 276737, .small 0 1, .part 5 0 97, .part 5 0 97, .part 5 0 97,
      .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 1 4 214785,
      .part 1 4 215041, .part 1 4 276737, .small 0 1, .part 1 4 214785, .part 1 4 215041,
      .part 1 4 276737, .small 0 1, .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 5 0 97]⟩,
  ⟨9, 3432398830065304857677021112960371972615974976990124212995076257415195210276786083165355902590606360154242905435926913370689697261224066993128829539724558608,
    4581236752, 147573952847374450688, .between 3 5, [
      .part 3 0 202020, .part 1 3 262933, .small 0 5, .part 1 3 262933, .part 1 3 262933,
      .part 1 3 262933, .part 1 3 262933, .part 1 4 275969, .part 8 0 5175, .part 8 0 5176,
      .earlier 11 0 654820258320 false, .part 1 4 275969, .part 8 0 5175, .part 8 0 5176,
      .earlier 11 0 654820258320 false, .part 1 3 262933, .part 1 3 262933, .part 1 3 262933,
      .part 1 3 262933, .part 1 3 262933, .part 1 3 262933, .part 1 3 262933, .part 1 3 262933,
      .part 1 4 275969, .part 8 0 5175, .part 8 0 5176, .earlier 11 0 654820258320 false]⟩,
  ⟨9, 3432398830065304857677021112960371972615974976990124212995076257415195210276786083165355902590606360154242905435926913370689697261224066993128829539724558608,
    4581236752, 147573952709935497216, .between 1 5, [
      .earlier 11 1 36344967696 false, .part 3 6 21, .small 0 1, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .part 3 6 21, .small 0 1, .part 1 3 197655, .part 1 3 197656, .small 0 1,
      .small 0 1, .part 1 3 197655, .part 1 3 197656, .small 0 1, .part 3 6 21, .part 3 6 21,
      .part 3 6 21, .part 3 6 21, .part 3 6 21, .part 3 6 21, .part 3 6 21, .part 3 6 21,
      .small 0 1, .part 1 3 197655, .part 1 3 197656, .small 0 1]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423121254721647317433926877630935844754649284013386259212732174247316209072154499285516560,
    286335248, 147573952709935497216, .between 2 4, [
      .earlier 10 22 1985229328 false, .earlier 10 12 1985229328 false, .small 0 2,
      .part 1 3 197653, .part 1 4 214529, .part 9 1 71, .earlier 11 2 36344967696 false,
      .part 0 5 197141, .part 1 11 275969, .small 0 2, .small 0 2, .part 0 5 197141,
      .part 1 11 275969, .small 0 2, .small 0 2, .part 1 3 197653, .part 1 4 214529, .part 9 1 71,
      .earlier 11 2 36344967696 false, .part 1 3 197653, .part 1 4 214529, .part 9 1 71,
      .earlier 11 2 36344967696 false, .part 0 5 197141, .part 1 11 275969, .small 0 2, .small 0 2]⟩,
  ⟨8, 47634102635436893179041115505847407510903552553490546065347729216992746273154885295574366157795721509935615108351287723355743451660091916560,
    286335248, 147573952709935497216, .between 2 4, [
      .part 5 12 5122, .small 0 2, .part 10 5 66, .part 1 4 214274, .part 1 4 214530, .small 0 2,
      .small 0 2, .part 10 5 66, .part 10 5 66, .part 10 5 66, .part 10 5 66, .part 10 5 66,
      .part 10 5 66, .part 10 5 66, .part 10 5 66, .part 1 4 214274, .part 1 4 214530, .small 0 2,
      .small 0 2, .part 1 4 214274, .part 1 4 214530, .small 0 2, .small 0 2, .part 10 5 66,
      .part 10 5 66, .part 10 5 66, .part 10 5 66]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022758187896226655990903083117346084837518213392,
    17965584, 147573952709935497216, .between 2 4, [
      .earlier 10 0 106181136 false, .earlier 10 13 106181136 false,
      .earlier 10 14 106181136 false, .part 0 6 200786, .part 0 9 144897,
      .earlier 11 3 1985229328 false, .part 0 5 197141, .part 0 6 204897,
      .earlier 11 4 1985229328 false, .part 0 5 197141, .part 0 6 204897,
      .earlier 11 4 1985229328 false, .part 0 6 200786, .part 0 9 144897,
      .earlier 11 3 1985229328 false, .part 0 6 200786, .part 0 9 144897,
      .earlier 11 3 1985229328 false, .part 0 5 197141, .part 0 6 204897,
      .earlier 11 4 1985229328 false, .part 1 11 275714, .part 1 11 275970, .small 0 2,
      .part 1 11 275714, .part 1 11 275970, .small 0 2, .part 1 3 197669, .part 1 3 197670,
      .small 0 2, .part 1 3 197669, .part 1 3 197670, .small 0 2, .part 1 3 197669,
      .part 1 3 197669, .part 1 11 275714, .part 1 3 197670, .part 1 11 275714, .part 1 11 275970,
      .small 0 2, .part 1 3 197669, .part 1 3 197669, .part 1 11 275714, .part 1 3 197670,
      .part 1 11 275714, .part 1 11 275970, .small 0 2]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022759581692801564154849429099738125360112337168,
    17961232, 147573952709935497216, .between 2 4, [
      .earlier 10 8 106119696 false, .small 0 2, .part 5 12 5122, .part 9 2 266322,
      .part 12 0 148993, .small 1 2, .part 5 12 5122, .part 5 12 5122, .part 5 12 5122,
      .part 5 12 5122, .part 5 12 5122, .part 5 12 5122, .part 9 2 266322, .part 12 0 148993,
      .small 1 2, .part 9 2 266322, .part 12 0 148993, .small 1 2, .part 5 12 5122,
      .part 5 12 5122, .part 5 12 5122]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409210558296947234022759581692801564154849429099738125360112337168,
    17961232, 120259084288, .between 2 3, [
      .earlier 11 6 106181136 false, .small 0 2, .small 0 2, .part 5 11 4928, .part 1 3 262933,
      .part 1 4 275969, .earlier 10 12 1985167888 false, .part 5 11 5168, .part 0 5 262677,
      .part 1 11 214529, .small 0 2, .part 5 11 5168, .part 0 5 262677, .part 1 11 214529,
      .small 0 2, .part 5 11 4928, .part 1 3 262933, .part 1 4 275969,
      .earlier 10 12 1985167888 false, .part 5 11 4928, .part 1 3 262933, .part 1 4 275969,
      .earlier 10 12 1985167888 false, .part 5 11 5168, .part 0 5 262677, .part 1 11 214529,
      .small 0 2]⟩,
  ⟨7, 630432099142347503312339486469666739957880715525134409212165234991493013033729858318997153505605320339867630353514768,
    17961232, 120259084288, .between 2 3, [
      .part 5 12 4866, .small 0 2, .part 10 5 50, .part 5 13 13314, .part 1 4 275714,
      .part 1 4 275970, .small 0 2, .part 10 5 50, .part 10 5 50, .part 10 5 50, .part 10 5 50,
      .part 10 5 50, .part 10 5 50, .part 10 5 50, .part 10 5 50, .part 5 13 13314,
      .part 1 4 275714, .part 1 4 275970, .small 0 2, .part 5 13 13314, .part 1 4 275714,
      .part 1 4 275970, .small 0 2, .part 10 5 50, .part 10 5 50, .part 10 5 50, .part 10 5 50]⟩,
  ⟨7, 630432099142347503312339486469666739987523490369887355650368608439759637708761104515305765489214207652546087137313040,
    17895696, 120259084288, .between 2 4, [
      .part 5 12 5122, .part 5 11 4928, .part 10 5 66, .small 0 2, .part 5 11 4928,
      .part 5 11 4928, .part 5 11 4928, .part 12 3 52, .part 10 5 66, .part 10 5 66, .part 10 5 66,
      .part 12 3 52, .part 10 5 66, .part 10 5 66, .part 10 5 66, .small 0 2, .part 5 11 4928,
      .part 5 11 4928, .part 5 11 4928, .small 0 2, .part 5 11 4928, .part 5 11 4928,
      .part 5 11 4928, .part 12 3 52, .part 10 5 66, .part 10 5 66, .part 10 5 66]⟩,
  ⟨7, 630432099142347503859152167665419721051006272304539757130868883955361300485901074633454424580216543078323107762536720,
    16912656, 120259084288, .between 2 3, [
      .part 9 2 200786, .part 1 3 262933, .part 1 4 275714, .part 5 11 4928, .part 1 3 262933,
      .part 1 3 262933, .part 5 11 5168, .part 1 4 275714, .part 1 4 275714, .part 5 11 5168,
      .part 1 4 275714, .part 1 4 275714, .part 5 11 4928, .part 1 3 262933, .part 1 3 262933,
      .part 5 11 4928, .part 1 3 262933, .part 1 3 262933, .part 5 11 5168, .part 1 4 275714,
      .part 1 4 275714]⟩,
  ⟨7, 10717345685419334181655773752106431874058293968764288861517613076991325494180895292994048634995062904333733379941859600,
    1184016, 120259084288, .between 2 3, [
      .part 12 0 144897, .part 1 4 275969, .part 1 4 275970, .part 5 11 4928, .part 1 3 262933,
      .part 1 4 275969, .part 5 11 5168, .part 0 5 262677, .part 1 4 275970, .part 5 11 5168,
      .part 0 5 262677, .part 1 4 275970, .part 5 11 4928, .part 1 3 262933, .part 1 4 275969,
      .part 5 11 4928, .part 1 3 262933, .part 1 4 275969, .part 5 11 5168, .part 0 5 262677,
      .part 1 4 275970]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423090172019371705768793851237093365367130172171497415083686788375097059508763446013329680,
    286396688, 147573952709935497216, .between 2 4, [
      .earlier 10 22 1985167888 false, .small 1 2, .part 5 12 5122, .part 9 2 266322,
      .part 12 0 148993, .part 5 0 114, .small 1 2, .part 5 12 5122, .part 5 12 5122,
      .part 5 12 5122, .part 5 12 5122, .part 5 12 5122, .part 5 12 5122, .part 5 12 5122,
      .part 5 12 5122, .part 9 2 266322, .part 12 0 148993, .part 5 0 114, .small 1 2,
      .part 9 2 266322, .part 12 0 148993, .part 5 0 114, .small 1 2, .part 5 12 5122,
      .part 5 12 5122, .part 5 12 5122, .part 5 12 5122]⟩,
  ⟨8, 186070713419675363981257326918471508297844527822423090172019371705768793851237093365367130172171497415083686788375097059508763446013329680,
    286396688, 120259084288, .between 2 3, [
      .earlier 11 12 1985229328 false, .earlier 10 12 1985167888 false, .small 0 2,
      .part 5 11 4928, .part 1 3 262933, .part 1 4 275969, .part 9 1 55,
      .earlier 11 2 36344906256 false, .part 5 11 5168, .part 0 5 262677, .part 1 11 214529,
      .small 0 2, .small 0 2, .part 5 11 5168, .part 0 5 262677, .part 1 11 214529, .small 0 2,
      .small 0 2, .part 5 11 4928, .part 1 3 262933, .part 1 4 275969, .part 9 1 55,
      .earlier 11 2 36344906256 false, .part 5 11 4928, .part 1 3 262933, .part 1 4 275969,
      .part 9 1 55, .earlier 11 2 36344906256 false, .part 5 11 5168, .part 0 5 262677,
      .part 1 11 214529, .small 0 2, .small 0 2]⟩,
  ⟨7, 630432099142347512061342385601714437447889623995619870624842958564342759093624207135299120567680505596294122541416720,
    16912656, 120259084288, .between 2 3, [
      .part 5 12 4866, .part 0 5 262677, .part 10 5 50, .part 5 13 13314, .part 0 5 262677,
      .part 0 5 262677, .part 10 5 50, .part 10 5 50, .part 10 5 50, .part 10 5 50, .part 10 5 50,
      .part 10 5 50, .part 5 13 13314, .part 0 5 262677, .part 0 5 262677, .part 5 13 13314,
      .part 0 5 262677, .part 0 5 262677, .part 10 5 50, .part 10 5 50, .part 10 5 50]⟩,
  ⟨7, 162021049479574134356807287736657908885564492767351603961128375018781969394795295293495671257747363662881796424181219600,
    1184016, 120259084288, .between 2 3, [
      .part 5 12 4866, .part 1 11 214529, .part 10 5 50, .part 5 13 13314, .part 1 4 275714,
      .part 1 11 214529, .part 10 5 50, .part 10 5 50, .part 10 5 50, .part 10 5 50, .part 10 5 50,
      .part 10 5 50, .part 5 13 13314, .part 1 4 275714, .part 1 11 214529, .part 5 13 13314,
      .part 1 4 275714, .part 1 11 214529, .part 10 5 50, .part 10 5 50, .part 10 5 50]⟩,
  ⟨8, 2977131414714805823690660749208408920215827352861724441652941736559423658521690059179070036827953146728383718040502172180865284629654929680,
    286396688, 120259084288, .between 2 3, [
      .part 5 12 4866, .small 0 2, .part 10 5 50, .part 5 13 13314, .part 1 4 275714,
      .part 1 4 275970, .small 0 2, .small 0 2, .part 10 5 50, .part 10 5 50, .part 10 5 50,
      .part 10 5 50, .part 10 5 50, .part 10 5 50, .part 10 5 50, .part 10 5 50, .part 10 5 50,
      .part 10 5 50, .part 5 13 13314, .part 1 4 275714, .part 1 4 275970, .small 0 2, .small 0 2,
      .part 5 13 13314, .part 1 4 275714, .part 1 4 275970, .small 0 2, .small 0 2, .part 10 5 50,
      .part 10 5 50, .part 10 5 50, .part 10 5 50, .part 10 5 50]⟩]

/-- The windows up to chunk 11 of the certificate for weight 4. -/
def known4_11 : List (List State) := known4_10 ++ [lines4_11.map Line.state]

/-- Chunk 11 of the certificate for weight 4 passes the check. -/
theorem check4_11 : chunkOK 4 parts known4_10 [] lines4_11 = true := by
  decide +kernel

end Cluster.Quiv.Certificate
